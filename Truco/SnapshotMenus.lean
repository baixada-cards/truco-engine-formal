import Truco.PlayerPrivacy
import Truco.EngineCorrespondence

/-! Snapshot sufficiency starts from the Rust player record. The observer
need not have the internal phase, the saved game or any previous messages. -/
namespace Truco.SnapshotMenus
open Engine RustViews RustTransitionModel EngineCorrespondence

private def unpack (r : PublicHand) : Public :=
  let phase := match r.handWinner, r.pendingDecision, r.pendingRaise with
    | some w, _, _ => Phase.done w
    | _, some p, _ => .decision p
    | _, _, some o => .pending o
    | _, _, _ => .play
  ⟨r.nextPlayer, r.handValue, phase, r.score, r.completed, r.currentLeader,
   r.currentPlays.head?.map (fun x => (x.1,x.2.2)), r.lastRaisedBy⟩

theorem unpack_record (v : Public) : unpack (publicRecord v) = v := by
  cases v with
  | mk _ _ ph _ _ _ lead _ => cases ph <;> cases lead <;> rfl

theorem same_view {h g : Hand} {p : Seat} (vh : Valid h) (vg : Valid g)
    (same : rustPrivate h (cached h) (RustAtomic.rawSeat p) =
      rustPrivate g (cached g) (RustAtomic.rawSeat p)) : SameMenuView h g p := by
  rw [hand_private h vh,hand_private g vg] at same
  have eq : (publicRecord h.publicView,h.hands p) = (publicRecord g.publicView,g.hands p) := by
    cases p <;> exact Except.ok.inj same
  have e := congrArg (fun v => (unpack v.1,v.2)) eq
  simp only [unpack_record] at e
  exact e

/-- For any two valid hands with the same Rust player snapshot, compare
both ordered numeric menus and the status of every numeric dispatch.
Successful actions may still reveal information in their successor views. -/
theorem sufficient {h g : Hand} (p : Seat) (vh : Valid h) (vg : Valid g)
    (same : rustPrivate h (cached h) (RustAtomic.rawSeat p) =
      rustPrivate g (cached g) (RustAtomic.rawSeat p)) :
    let id := RustAtomic.rawSeat p
    numericMenu h id = numericMenu g id ∧
    numericStrategic h id = numericStrategic g id ∧
    ∀ a, (numericDispatch h id a).map (fun r => r.map (fun _ => ())) =
      (numericDispatch g id a).map (fun r => r.map (fun _ => ())) := by
  have v := same_view vh vg same
  have enc : RustLifecycle.inputSeat (RustAtomic.rawSeat p) = some p := by cases p <;> rfl
  simp only [numeric_legal_actions h vh,numeric_legal_actions g vg,
    numeric_strategic_actions h vh,numeric_strategic_actions g vg,
    numeric_apply_action h vh,numeric_apply_action g vg,enc,same_menu_query v vh vg,
    true_and,Option.map_some,Option.some.injEq]
  intro a
  have e := same_menu_step_status v vh vg a
  cases x : h.step p a <;> cases y : g.step p a <;>
    simp [x,y,Except.map] at e ⊢ <;> assumption

end Truco.SnapshotMenus
