import Truco.RustWire
import Truco.RustDispatch
import Truco.RustMatchImport
import Truco.RustNormalizeExtracted
import Truco.RustBiddingEquivalence
import Truco.RustLinkedProof

/-! Composition of the source-linked import and action projections. The
domain begins after JSON parsing. The schema adapter handles positional
records before the field decoder. No assumption of successful import. -/
namespace Truco.RustPipeline
open Engine RustValidationExtracted

noncomputable def hand (e : Export) : Except Error Hand :=
  (RustNormalizeExtracted.normalize e).bind fun h =>
    (runChecks (RustLinkedChecks.exportedChecks h e.leader e.nextPlayer e.matchWinner)).map fun _ => h

theorem hand_eq (e : Export) : hand e = RustMatch.fromExport e := by
  simp only [hand, RustNormalizeExtracted.normalize_eq, RustLinkedChecks.checks_eq, extracted_checks, RustMatch.fromExport]

noncomputable def load (j : Lean.Json) : Except Error RustMatch.State :=
  (RustWire.matchState (RustWire.Shape.asMatchState j)).bind (RustMatchImport.fromState (RustMatchImport.fromExport hand))

theorem load_eq (j : Lean.Json) :
    load j = (Wire.readGame (RustWire.Shape.asMatchState j)).map RustMatch.encode := by
  unfold load
  rw [funext hand_eq, funext RustMatchImport.from_export_eq,
      funext (RustMatchImport.from_state_eq RustMatch.fromExport),
      ← RustWire.decode_eq]
  cases RustWire.matchState (RustWire.Shape.asMatchState j) with
  | error => rfl
  | ok x => exact RustMatch.load_eq x

theorem run_eq (j : Lean.Json) (cs : List Command) :
    (load j).bind (fun x => RustMatchModel.executeAll (RustMatchModel.withCaches x) cs) =
    ((Wire.readGame (RustWire.Shape.asMatchState j)).bind (fun g => replay g cs)).map
      RustMatchModel.encode := by
  unfold load
  rw [funext hand_eq, funext RustMatchImport.from_export_eq,
      funext (RustMatchImport.from_state_eq RustMatch.fromExport)]
  rw [← RustWire.decode_eq]
  cases RustWire.matchState (RustWire.Shape.asMatchState j) with
  | error => rfl
  | ok s => exact RustMatchModel.import_and_execute s cs

theorem accepted_replay {j : Lean.Json} {x : RustMatch.State} (ok : load j = .ok x) :
    ∃ g d s cs actual, x = RustMatch.encode g ∧
      newGame d s = .ok (.waiting d s) ∧ replay (.waiting d s) cs = .ok actual ∧
      Reproduces actual g := by
  rw [load_eq] at ok
  cases e : Wire.readGame (RustWire.Shape.asMatchState j) with
  | error => simp [e, Except.map] at ok
  | ok g =>
    simp [e, Except.map] at ok
    obtain ⟨d,s,cs,a,init,path,rel⟩ := Wire.accepted_json_replay e
    exact ⟨g,d,s,cs,a,ok.symm,init,path,rel⟩

theorem action_eq (j : Lean.Json) (h : Hand) (p : Seat) (v : Valid h) :
    (RustWire.action j).bind (RustDispatch.dispatch h p) =
    (Wire.readAction j).bind (h.step p) := by
  rw [RustWire.action_eq, funext (fun a => RustDispatch.step_eq h p a v)]

end Truco.RustPipeline
