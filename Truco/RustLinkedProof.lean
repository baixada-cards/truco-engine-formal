import Truco.RustLinkedChecks
import Truco.RustValidationProof

namespace Truco.RustLinkedChecks
open Engine RustExtracted RustBiddingEquivalence

theorem bare_live (h : Hand) :
    RustBiddingExtracted.live h = true ↔ RustValidationExtracted.bareLiveBidding h := by
  cases ph : h.phase with
  | decision => simp [RustBiddingExtracted.live,RustValidationExtracted.bareLiveBidding,ph]
  | pending o =>
    by_cases e : RustExtracted.eleven h.score <;>
      simp [RustBiddingExtracted.live,RustValidationExtracted.bareLiveBidding,ph,RustBiddingEquivalence.accepted,e,
        List.any_eq_true,List.contains_iff_mem,RustValidator.offer,ordinary_turn,pending_offers]
  | play | done =>
    simp [RustBiddingExtracted.live,RustValidationExtracted.bareLiveBidding,ph,RustBiddingEquivalence.accepted,
      List.any_eq_true]

/-- Equality of ordered lists retains the entire sequence of checks,
including the first error even on malformed typed snapshots. -/
theorem checks_eq (h : Hand) (leader : Seat) (next winner : Option Seat) :
    exportedChecks h leader next winner =
    RustValidationExtracted.exportedChecks h leader next winner := by
  simp only [exportedChecks, RustValidationExtracted.exportedChecks,
    finishedChecks, RustValidationExtracted.finishedChecks,
    liveChecks, RustValidationExtracted.liveChecks, sharedChecks,
    RustValidationExtracted.sharedChecks, livePrechecks, RustValidationExtracted.livePrechecks,
    RustBoardExtracted.check_leaders, RustBoardExtracted.check_counts,
    RustBoardExtracted.completed_round, RustBoardExtracted.physical_unique,
    RustBoardExtracted.ids_unique, bare_live, finished, RustMatchImport.ladder,
    Option.some.injEq, decide_eq_true_eq]
  rfl

end Truco.RustLinkedChecks
