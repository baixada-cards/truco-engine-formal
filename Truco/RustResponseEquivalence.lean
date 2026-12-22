import Truco.RustTransitionEquivalence

/-! The mechanically extracted Rust response operands and raise guards agree
with the independent hand model. Plans are evaluated at the same validated
active turn as the corresponding Rust response body. -/
namespace Truco.RustResponseEquivalence
open Engine RustExtracted RustTransitionModel RustEquivalence RustTransitionEquivalence

def pending (h : Hand) : Option Offer :=
  match h.phase with
  | .pending o => some o
  | _ => none

def decision (h : Hand) : Option Seat :=
  match h.phase with
  | .decision p => some p
  | _ => none

/-- Rust's raw raise guard has a potentially different result on an already
ended hand; the engine calls it only after ensuring an active turn. -/
theorem raise_guard (h : Hand) (p : Seat) (act : h.actor = some p) :
    raiseAvailableRaw (pending h) (decision h) h.stake.points h.score h.last p =
      raiseAvailable h p := by
  cases ph : h.phase <;> simp [raiseAvailableRaw,pending,decision,raiseAvailable,ph]
  simp [Hand.actor,ph] at act

theorem reraise_guard (h : Hand) (p : Seat) :
    reRaiseAvailableRaw (pending h) h.last p = reRaiseAvailable h p := by
  cases ph : h.phase <;> simp [reRaiseAvailableRaw,pending,reRaiseAvailable,ph]

private theorem ensured (h : Hand) (p : Seat) (act : h.actor = some p) :
    ensureActive h p = .ok () := by
  cases ph : h.phase <;> simp [ensureActive,next_player,act,ph]
  simp [Hand.actor,ph] at act

/-- The source operands for accepting an offer are exactly the accepted
stake and restored normal card turn in the actual Lean successor. -/
theorem accept_raise_plan (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    (acceptRaisePlan (pending h) h.leader h.lead).map (fun (k,q) => (k,some q)) =
      (h.step p .acceptRaise).map (fun g => (g.stake.points,g.actor)) := by
  rw [← apply_action h p .acceptRaise v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [acceptRaisePlan,pending,ph,Except.map]
  case pending o =>
    cases ld : h.lead <;> simp [Hand.actor,Hand.cardTurn,Hand.leader,other_player,ld]

/-- The source operands for accepting the eleven decision produce the new
three-point stake and return control to the first round leader. -/
theorem accept_eleven_plan (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    (acceptElevenPlan (decision h) h.leader).map (fun (k,q) => (k,some q)) =
      (h.step p .acceptEleven).map (fun g => (g.stake.points,g.actor)) := by
  rw [← apply_action h p .acceptEleven v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [acceptElevenPlan,decision,ph,Except.map]
  case decision q =>
    have terms := (status_live v.status act).2.1
    have empty : h.lead = none := by
      simp only [Hand.liveTerms,ph,Bool.and_eq_true,Option.isNone_iff_eq_none] at terms
      exact terms.2
    simp [Hand.actor,Hand.cardTurn,Hand.leader,empty,Stake.points]

def finishPlan (h : Hand) (plan : Except Error (Seat × Nat)) : Except Error Hand :=
  plan.map (fun (w,points) => endHand h w points)

/-- Folding an unanswered offer settles the parsed previous value, not the
requested target. No-pending-raise errors remain explicit in the plan. -/
theorem fold_raise_plan (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    finishPlan h (foldRaisePlan (pending h)) = h.step p .fold := by
  rw [← apply_action h p .fold v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [finishPlan,foldRaisePlan,pending,ph,Except.map]

theorem fold_eleven_plan (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    finishPlan h (foldElevenPlan (decision h)) = h.step p .foldEleven := by
  rw [← apply_action h p .foldEleven v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [finishPlan,foldElevenPlan,decision,ph,Except.map]

/-- The parsed concession operand uses the outstanding offer's previous
value when present; otherwise it uses the currently accepted stake. -/
theorem concede_plan (h : Hand) (p : Seat) (v : Valid h) (act : h.actor = some p) :
    finishPlan h (.ok (concedePlan (pending h) h.stake.points p)) = h.step p .concede := by
  rw [← apply_action h p .concede v]
  simp only [RustTransitionModel.apply,ensured h p act]
  cases ph : h.phase <;> simp [finishPlan,concedePlan,pending,ph,Except.map]

end Truco.RustResponseEquivalence
