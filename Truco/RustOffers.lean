import Truco.RustEquivalence

/-! Reviewed model of validation.rs::pending_offers in the review branch.
The candidate source check guards this function separately from the original pins. -/
namespace Truco.RustExtracted
open Engine

def offerLoop (value : Nat) (bidder : Seat) : Nat → List (Nat × Nat × Seat)
  | 0 => []
  | fuel + 1 =>
    match nextRaise value with
    | none => []
    | some next => (value,next,bidder) :: offerLoop next (otherPlayer bidder) fuel

def pendingOffers (value : Nat) (last : Option Seat) (actor : Seat) :=
  if last = some actor then [] else offerLoop value actor 4

end Truco.RustExtracted

namespace Truco.RustEquivalence
open Engine RustExtracted

/-- Four iterations suffice even for an opening raise all the way to twelve. -/
theorem offer_loop_stable (k : Stake) (actor : Seat) (extra : Nat) :
    offerLoop k.points actor (extra + 4) = offerLoop k.points actor 4 := by
  cases k <;> cases extra <;> rfl

private theorem pair_test (k prev : Stake) (actor : Seat) :
    ∀ p : Seat, (prev.points, (prev.next.map Stake.points).getD 0, p) ∈
      offerLoop k.points actor 4 ↔
      k.points ≤ prev.points ∧ prev.next.isSome ∧ p = pendingSeat actor k prev := by
  cases k <;> cases prev <;> cases actor <;> decide

/-- Membership in the imperative offer sequence agrees with the parity test
for every accepted value, candidate offer, bidder, actor and previous raiser. -/
theorem pending_offers (k prev target : Stake) (last : Option Seat) (actor p : Seat)
    (ladder : prev.next = some target) :
    (prev.points,target.points,p) ∈ pendingOffers k.points last actor ↔
      last ≠ some actor ∧ k.points ≤ prev.points ∧ p = pendingSeat actor k prev := by
  by_cases eq : last = some actor
  · simp [pendingOffers,eq]
  · simpa [pendingOffers,eq,ladder] using pair_test k prev actor p

/-- Last bidders available in an ordinary hand before opening a new chain.
A player can start at either of the first two card turns once a lead exists. -/
def acceptedRaisers (unplayed : Bool) (k : Stake) (actor : Seat) : List (Option Seat) :=
  if k == .one then [none]
  else if unplayed then [openingLast actor k]
  else [some true, some false]

private theorem can_start (empty : Bool) (k : Stake) (p : Seat) :
    (∃ last ∈ acceptedRaisers empty k p, last ≠ some p) ↔
      (!empty || stakeIndex k % 2 == 0) = true := by
  cases empty <;> cases k <;> cases p <;> simp [acceptedRaisers,openingLast,stakeIndex]

/-- The existential search over prior bidders and unanswered offers agrees
with the complete live pending-offer check, including the no-card case. -/
theorem live_pending (h : Hand) (o : Offer) (phase : h.phase = .pending o) :
    h.liveTerms = true ↔ Engine.eleven h.score = false ∧ h.last = some o.bySeat ∧
      o.previous.next = some o.target ∧
      ∃ last ∈ acceptedRaisers h.unplayed h.stake h.cardTurn,
        (o.previous.points,o.target.points,o.bySeat) ∈
          pendingOffers h.stake.points last h.cardTurn := by
  simp only [Hand.liveTerms,phase,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    beq_iff_eq,Hand.openingBidAllowed,← can_start h.unplayed h.stake h.cardTurn]
  constructor
  · rintro ⟨⟨⟨⟨⟨ordinary,le⟩,step⟩,last⟩,bidder⟩,prior,mem,ne⟩
    exact ⟨ordinary,last,step,prior,mem,(pending_offers _ _ _ _ _ _ step).mpr ⟨ne,le,bidder⟩⟩
  · rintro ⟨ordinary,last,step,prior,mem,offer⟩
    obtain ⟨ne,le,bidder⟩ := (pending_offers _ _ _ _ _ _ step).mp offer
    exact ⟨⟨⟨⟨⟨ordinary,le⟩,step⟩,last⟩,bidder⟩,prior,mem,ne⟩

end Truco.RustEquivalence
