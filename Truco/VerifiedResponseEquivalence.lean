import Truco.VerifiedResponseSource
import Truco.RustPlayExtracted

namespace Truco.VerifiedResponse
open Engine RustTransitionModel RustEquivalence RustResponseEquivalence RustTransitionEquivalence

/-- The typed projection of the Rust mutable response fields. The enclosing
validator/transition invariants justify using derived fields for the caches. -/
def fields (h : Hand) : State :=
  ⟨pending h, decision h, h.stake.points, h.leader, h.lead, h.actor, h.winner,
    h.score, RustExtracted.scoreWinner h.score⟩

/-- Both interpreted and fused end_hand select the same scores, winners, and
cleared decision/raise/current-player fields as the existing transition. -/
theorem compiled_end_projection (h : Hand) (w : Seat) (points : Nat) :
    compiledEnd (fields h) w points = fields (endHand h w points) := by
  simp [compiledEnd,fields,endHand,pending,decision,Hand.actor,Hand.winner,Hand.leader]

theorem source_end_projection (h : Hand) (w : Seat) (points : Nat) :
    sourceEnd (fields h) w points = fields (endHand h w points) := by
  rw [end_correct,compiled_end_projection]

/-- Composition point for the separate verified card-play/resolve source. -/
theorem play_close_projection (h : Hand) (w : Seat) (points : Nat) :
    sourceEnd (fields h) w points = fields (RustPlayExtracted.close h w points h.leader).hand := by
  rw [source_end_projection]
  rfl

private theorem ensured (h : Hand) (p : Seat) (act : h.actor = some p) : ensureActive h p = .ok () := by
  cases ph : h.phase <;> simp [ensureActive,next_player,act,ph]
  simp [Hand.actor,ph] at act

/-- Actual accept-raise handler, with all affected mutable fields. -/
theorem accept_raise (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    interpret acceptRaise (fields h) p = (h.step p .acceptRaise).map fields := by
  rw [← compile_correct,← apply_action h p .acceptRaise v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [acceptRaise,compile,fields,pending,decision,ph,Except.map,Missing.error]
  case pending o => cases h.lead <;> simp [Next.read,OfferValue.read,Hand.actor,Hand.cardTurn,Hand.winner,
    Hand.leader,other_player,ph]

/-- Actual accept-eleven handler. A validated pending eleven decision has no
lead, so returning to the current round leader gives the correct actor. -/
theorem accept_eleven (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    interpret acceptEleven (fields h) p = (h.step p .acceptEleven).map fields := by
  rw [← compile_correct,← apply_action h p .acceptEleven v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [acceptEleven,compile,fields,pending,decision,ph,Except.map,Missing.error]
  case decision q =>
    have terms := (status_live v.status act).2.1
    have empty : h.lead = none := by
      simp only [Hand.liveTerms,ph,Bool.and_eq_true,Option.isNone_iff_eq_none] at terms
      exact terms.2
    simp [Next.read,Constant.value,Hand.actor,Hand.cardTurn,Hand.winner,Hand.leader,empty,ph,Stake.points]

/-- Folding a pending raise uses the immediately previous value and clears
all active-turn metadata through the verified end-hand routine. -/
theorem fold_raise (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    interpret foldRaise (fields h) p = (h.step p .fold).map fields := by
  rw [← compile_correct,← apply_action h p .fold v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [foldRaise,compile,fields,pending,decision,ph,Except.map,Missing.error]
  case pending o =>
    simpa [fields,pending,decision,ph,OfferValue.read] using compiled_end_projection h o.bySeat o.previous.points

theorem fold_eleven (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    interpret foldEleven (fields h) p = (h.step p .foldEleven).map fields := by
  rw [← compile_correct,← apply_action h p .foldEleven v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [foldEleven,compile,fields,pending,decision,ph,Except.map,Missing.error]
  case decision q =>
    simpa [fields,pending,decision,ph,Constant.value] using compiled_end_projection h (RustExtracted.otherPlayer q) 1

theorem concede_hand (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    interpret concede (fields h) p = (h.step p .concede).map fields := by
  rw [← compile_correct,← apply_action h p .concede v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [concede,compile,fields,pending,decision,ph,Except.map,OfferValue.read] <;>
    apply compiled_end_projection

end Truco.VerifiedResponse
