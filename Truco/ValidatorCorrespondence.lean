import Truco.ImportAudit
import Truco.HelperAudit

namespace Truco.ValidatorCorrespondence
open Engine VerifiedValidator RustValidationExtracted RustValidator

/-- The shared procedure checks no current-player or current-leader equality.
Those checks occur in the live and finished callers. -/
def sharedConditions (h : Hand) : Prop :=
  validScores h.score = true ∧ h.rounds.length ≤ 3 ∧
  (∀ r ∈ h.rounds, roundContent h.turnup.rank r) ∧ prefixCheck h ∧
  leaders (!h.dealer) h.rounds ∧ firstVisible h ∧
  (h.turnup :: (physicalCards h).map Held.face).Nodup ∧
  ((physicalCards h).map Held.id).Nodup ∧ (∀ p, countCheck h p)

private theorem onlyInvalid (checks : List Check) (only : invalidOnly checks) :
    runChecks checks = @ite _ (passes checks) (Classical.propDecidable _) (.ok ()) (.error .invalidState) := by
  classical
  induction checks with
  | nil => simp [runChecks,passes]
  | cons c cs ih =>
    obtain ⟨prop,e⟩ := c
    simp only [invalidOnly] at only
    by_cases test : prop <;> simp [runChecks,passes,test,only.1,ih only.2]

theorem shared_result (h : Hand) (l p : Seat) (n w : Option Seat) :
    eval (body shared h l n w p) =
      @ite _ (sharedConditions h) (Classical.propDecidable _) (.ok ()) (.error .invalidState) := by
  classical
  have only : invalidOnly (RustLinkedChecks.sharedChecks h) := by
    simp [RustLinkedChecks.sharedChecks,RustLinkedChecks.scoreChecks,invalidOnly]
  have exclusive : ¬ (decision h ≠ none ∧ pending h ≠ none) := by
    cases e : h.phase <;> simp [decision,pending,e]
  rw [← compile_correct,shared_eq,onlyInvalid _ only]
  have test : passes (RustLinkedChecks.sharedChecks h) ↔ sharedConditions h := by
    simp [RustLinkedChecks.sharedChecks,RustLinkedChecks.scoreChecks,passes,exclusive,
      RustBoardExtracted.completed_round,RustBoardExtracted.check_leaders,
      RustBoardExtracted.check_counts,RustBoardExtracted.physical_unique,
      RustBoardExtracted.ids_unique,sharedConditions,validScores,firstVisible,
      and_assoc,not_or]
    intros
    omega
  rw [propext test]

theorem finished_result (h : Hand) (l p : Seat) (n w : Option Seat)
    (finishedHand : h.winner = some p) :
    eval (body finished h l n w p) = validateNormalized h l n w := by
  rw [← validate]
  simp only [exported,finishedHand]

end Truco.ValidatorCorrespondence
