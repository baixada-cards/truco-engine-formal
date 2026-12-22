import Truco.RustDispatch
import Truco.RustMenus
import Truco.Completeness

namespace Truco.RustActionContract
open Engine RustTransitionModel

/-- The .expect call in the pending branch of legal_actions has a value
whenever the guard permits that branch, even before validation. -/
theorem counteroffer_defined {h : Hand} {p : Seat} {o : Offer}
    (ph : h.phase = .pending o) (allowed : reRaiseAvailable h p = true) :
    ∃ n, RustExtracted.nextRaise o.target.points = some n := by
  cases e : RustExtracted.nextRaise o.target.points with
  | none => simp [reRaiseAvailable, ph, e] at allowed
  | some n => exact ⟨n,rfl⟩

/-- On a valid hand the generated dispatcher implements exactly the
relational rules, including turn ownership. -/
theorem dispatch_move {h g : Hand} {p : Seat} {a : Action} (v : Valid h) :
    RustDispatch.dispatch h p a = .ok g ↔ h.actor = some p ∧ Move h p a g := by
  rw [RustDispatch.step_eq h p a v, step_iff v.unique]

/-- A successful dispatch is possible precisely for a listed action.
An error from the query cannot hide an executable action. -/
theorem listed_iff {h : Hand} (p : Seat) (a : Action) (v : Valid h) :
    (∃ xs, RustMenus.legal h p = .ok xs ∧ a ∈ xs) ↔
    ∃ g, RustDispatch.dispatch h p a = .ok g := by
  simp only [RustMenus.legal_query h p v, RustDispatch.step_eq h p a v, ← legal_iff]
  by_cases act : h.actor = some p
  · simp [Hand.query, act]
  · simp [Hand.query, act, Hand.legal, Hand.choices]

end Truco.RustActionContract
