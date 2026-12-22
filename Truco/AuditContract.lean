import Truco.MoveAudit
import Truco.ImportAudit
import Truco.InterfaceAudit

/-! Cross-check that the literal handler fields determine the whole typed
hand. Use that fact at every prefix of a session from the direct importer. -/
namespace Truco.AuditContract
open Engine MoveAudit.HandStores RustMatchModel

private def stake : Nat → Stake
  | 3 => .three
  | 6 => .six
  | 9 => .nine
  | 12 => .twelve
  | _ => .one

private def phase (r : VerifiedResponse.State) : Phase :=
  match r.winner,r.pendingRaise,r.pendingDecision with
  | some p,_,_ => .done p
  | _,some o,_ => .pending o
  | _,_,some p => .decision p
  | _,_,_ => .play

/-- A left inverse on handler outputs. The separate cache equality in
checked_full_step also compares first leader, next player, leader and match winner. -/
def unpack (s : Static × VerifiedResponse.State) : Hand :=
  ⟨s.1.dealer,s.2.score,s.1.turnup,s.1.hands,stake s.2.value,phase s.2,
    s.1.rounds,s.2.lead,s.1.last⟩

theorem lossless (h : Hand) : unpack (expected h) = h := by
  cases h with
  | mk d s t cs k ph rs ld l => cases k <;> cases ph <;> rfl

theorem literal_move (h k : Hand) (p : Seat) (a : Action) (v : Valid h) :
    checkedDispatch h p a = some (.ok (expected k)) ↔ h.actor = some p ∧ Move h p a k := by
  rw [checked_full_step h p a v, ← step_iff v.unique]
  cases h.step p a with
  | error => simp [Except.map]
  | ok g =>
    simp only [Except.map,Option.some.injEq,Except.ok.injEq]
    exact ⟨fun eq => by simpa only [lossless] using congrArg unpack eq,congrArg expected⟩

def Ready (x : State) (g : Game) : Prop :=
  RustContract.Corresponds x g ∧
  (∀ q cs, InterfaceAudit.History.transcript q x cs =
    InterfaceAudit.History.specTranscript q g cs) ∧
  (∀ rs, InterfaceAudit.Api.trace InterfaceAudit.Api.run x rs =
    (InterfaceAudit.Api.trace InterfaceAudit.Api.spec g rs).map RustSession.liftPair) ∧
  (∀ h, g = .seated h → ∀ p a k,
    checkedDispatch h p a = some (.ok (expected k)) ↔ h.actor = some p ∧ Move h p a k)

theorem ready {x : State} {g : Game} (c : RustContract.Corresponds x g) : Ready x g := by
  obtain ⟨rfl,v,_⟩ := c
  refine ⟨RustContract.corresponds g v,fun q cs => InterfaceAudit.History.trace_eq q g v cs,
    fun rs => (InterfaceAudit.Api.session g v rs).1,?_⟩
  rintro h rfl p a k
  exact literal_move h k p a v

def Audited (x : State) (g : Game) : Prop :=
  Ready x g ∧ ∀ rs,
    RustSession.trace RustSession.rust x rs =
      (RustSession.trace RustSession.spec g rs).map RustSession.liftPair ∧
    ∀ f ∈ RustSession.trace RustSession.rust x rs, ∃ y, Ready f.2 y

theorem sessions {x : State} {g : Game} (s : RustContract.AllSessions x g) : Audited x g := by
  refine ⟨ready s.1,fun rs => ⟨(s.2 rs).1,?_⟩⟩
  intro f mem
  obtain ⟨y,c⟩ := (s.2 rs).2 f mem
  exact ⟨y,ready c⟩

theorem fresh {id : Nat} {score : Scores} {x : State}
    (ok : RustLifecycle.initial id score = .ok x) :
    ∃ g, RustSession.newFor id score = .ok g ∧ Audited x g := by
  obtain ⟨g,e,s⟩ := RustContract.fresh ok
  exact ⟨g,e,sessions s⟩

theorem restored {s : SavedGame} {x : State} (ok : ImportAudit.fromMatchDirect s = .ok x) :
    ∃ g, loadGame s = .ok g ∧ Audited x g ∧
      ∃ d scores cs actual, newGame d scores = .ok (.waiting d scores) ∧
        replay (.waiting d scores) cs = .ok actual ∧
        RustLifecycle.executeAll (encode (.waiting d scores)) cs = .ok (encode actual) ∧
        Reproduces actual g := by
  obtain ⟨g,e,all,path⟩ := ImportAudit.match_replay ok
  exact ⟨g,e,sessions all,path⟩

end Truco.AuditContract
