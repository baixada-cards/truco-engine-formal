import Truco.ByteJsonProof
import Truco.SerdeVisitor
import Truco.SerdeIntegerSources
import Truco.SerdeString
import Truco.VerifiedShape
import Truco.VerifiedAction
import Truco.RustPipeline
import Truco.VerifiedHandlers

/-! The Rust-side semantics below use the verified record interpreter and the
source-linked typed import. The executable side uses the compiled adapter
and Lean engine. The source projection traverses containers in forward
order and builds string scratch buffers with the MIR-backed escape reader.
It still shares the UTF-8 validator, fuel policy, map representation and
non-byte numeric fallback with ByteJson. -/
namespace Truco.VerifiedBytes
open Engine VerifiedSchema

def parseAs {α : Type} (read : Lean.Json → Wire.Read α) (bs : ByteArray) : Wire.Read α :=
  match ByteJson.parse bs with
  | none => .error .invalidState
  | some j => read j

/-- The checked unsigned-byte scanner classifies numeric payloads. Other
numbers can also occur in ignored fields, where their grammar and finite
range still matter. The fallback for those is a shared assumption. -/
def number (xs : ByteJson.Bytes) : Option (Lean.Json × ByteJson.Bytes) :=
  match SerdeInteger.readByte xs with
  | some (n,rest) => some (.num (Lean.JsonNumber.fromNat n),rest)
  | none => SerdeDispatch.gatedNumber xs

theorem number_eq (xs : ByteJson.Bytes) : number xs = ByteJson.readNumber xs := by
  unfold number
  cases e : SerdeInteger.readByte xs with
  | none => exact SerdeDispatch.readNumberGate_eq xs
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    exact ((SerdeInteger.readByte_number xs rest n).mp e).1.symm

def fromSlice := SerdeVisitor.parseWith SerdeString.read number

theorem fromSlice_eq (bs : ByteArray) : fromSlice bs = ByteJson.parse bs :=
  SerdeVisitor.parseWith_eq _ _ SerdeString.read_eq number_eq bs

def projectAs {α : Type} (read : Lean.Json → Wire.Read α) (bs : ByteArray) : Wire.Read α :=
  match fromSlice bs with
  | none => .error .invalidState
  | some j => read j

theorem project_eq {α : Type} (read : Lean.Json → Wire.Read α) (bs : ByteArray) :
    projectAs read bs = parseAs read bs := by
  rw [projectAs, fromSlice_eq]; rfl

def decode (bs : ByteArray) : Wire.Read Game :=
  parseAs (fun j => Wire.readGame (compile fields 6 .matchState j)) bs

noncomputable def load (bs : ByteArray) : Wire.Read RustMatch.State :=
  projectAs (fun j =>
    (RustWire.matchState (semantics fields 6 .matchState j)).bind
      (RustMatchImport.fromState (RustMatchImport.fromExport RustPipeline.hand))) bs

theorem load_eq (bs : ByteArray) : load bs = (decode bs).map RustMatch.encode := by
  unfold load decode
  rw [project_eq]
  unfold parseAs
  rw [← compile_correct, show compile fields 6 .matchState = _ from match_eq 0]
  cases ByteJson.parse bs with
  | none => rfl
  | some j => exact RustPipeline.load_eq j

theorem run_eq (bs : ByteArray) (cs : List Command) :
    (load bs).bind (fun x => RustMatchModel.executeAll (RustMatchModel.withCaches x) cs) =
    ((decode bs).bind (fun g => replay g cs)).map RustMatchModel.encode := by
  unfold load decode
  rw [project_eq]
  unfold parseAs
  rw [← compile_correct, show compile fields 6 .matchState = _ from match_eq 0]
  cases ByteJson.parse bs with
  | none => rfl
  | some j => exact RustPipeline.run_eq j cs

theorem replay_of_bytes {bs : ByteArray} {g : Game} (ok : decode bs = .ok g) :
    String.validateUTF8 bs = true ∧ ∃ d s cs actual,
      newGame d s = .ok (.waiting d s) ∧ replay (.waiting d s) cs = .ok actual ∧
      Reproduces actual g := by
  unfold decode parseAs at ok
  cases e : ByteJson.parse bs with
  | none => simp [e] at ok
  | some j =>
    simp only [e] at ok
    exact ⟨(ByteJson.parse_complete bs j e).1, Wire.accepted_json_replay ok⟩

/-- Every successful load through the recursive visitor returns a typed
match admitting a legal replay, with exactly the same omissions allowed
as for the executable importer. -/
theorem projected_replay {bs : ByteArray} {x : RustMatch.State} (ok : load bs = .ok x) :
    String.validateUTF8 bs = true ∧ ∃ g d s cs actual, x = RustMatch.encode g ∧
      newGame d s = .ok (.waiting d s) ∧ replay (.waiting d s) cs = .ok actual ∧
      Reproduces actual g := by
  rw [load_eq] at ok
  cases e : decode bs with
  | error => simp [e, Except.map] at ok
  | ok g =>
    simp [e, Except.map] at ok
    obtain ⟨valid,d,s,cs,a,init,path,rel⟩ := replay_of_bytes e
    exact ⟨valid,g,d,s,cs,a,ok.symm,init,path,rel⟩

theorem action_eq (bs : ByteArray) (h : Hand) (p : Seat) (v : Valid h) :
    (parseAs VerifiedAction.decode bs).bind (RustDispatch.dispatch h p) =
    (parseAs Wire.readAction bs).bind (h.step p) := by
  rw [funext VerifiedAction.decoder_eq, funext (fun a => RustDispatch.step_eq h p a v)]

/-- Use the source interpreter for the action tag and for the parsed Rust
dispatcher. An unsupported dispatcher would yield none. The actual source
yields the same result as decoding and stepping in Lean, including errors. -/
def sourceAction (j : Lean.Json) : Wire.Read Action := do
  VerifiedAction.interpret VerifiedAction.variants j (← Wire.str (Wire.field j "type"))

theorem source_decoder_eq : sourceAction = Wire.readAction := by
  funext j
  rw [← VerifiedAction.decoder_eq]
  simp only [sourceAction, VerifiedAction.decode, VerifiedAction.correct]

theorem source_action_eq (bs : ByteArray) (h : Hand) (p : Seat) (v : Valid h) :
    (VerifiedDispatch.parseProgram VerifiedDispatch.engineSource).map
      (fun prog => (projectAs sourceAction bs).bind (VerifiedDispatch.evalProgram prog h p)) =
    some ((parseAs Wire.readAction bs).bind (h.step p)) := by
  rw [project_eq, source_decoder_eq]
  cases parseAs Wire.readAction bs with
  | error => rw [VerifiedDispatch.parsed_engine_source]; rfl
  | ok a => exact VerifiedDispatch.source_step h p a v

/-- Byte input through the source tag interpreter and independently checked
handler bodies. Outer none would signal a missing source witness. -/
noncomputable def handlerResult (bs : ByteArray) (h : Hand) (p : Seat) : VerifiedHandlers.Result :=
  match projectAs sourceAction bs with
  | .error e => some (.error e)
  | .ok a => VerifiedHandlers.run h p a

theorem handler_eq (bs : ByteArray) (h : Hand) (p : Seat) (v : Valid h) :
    handlerResult bs h p =
      some (((parseAs VerifiedAction.decode bs).bind (h.step p)).map VerifiedResponse.fields) := by
  rw [handlerResult, project_eq, source_decoder_eq, funext VerifiedAction.decoder_eq]
  cases parseAs Wire.readAction bs with
  | error => rfl
  | ok a => exact VerifiedHandlers.step h p a v

end Truco.VerifiedBytes
