import Truco.Reachability

/-! Typed witnesses for the two corrected canonical fixtures:
  engine/fixtures/errors-and-invalid-actions/re-raise-at-12-is-illegal.json
  engine/fixtures/raises/no-raise-after-12.json

Seats 0 and 1 map to true and false. The turn-up is Ace of Spades.
The first fixture records the opening seven of diamonds already played;
the second has no cards played. -/
namespace Truco.Engine.OpeningEvidence

private def card (id : String) (r : Rank) (s : Suit) : Held := ⟨id,⟨r,s⟩⟩
private def lead : Held := card "p0c0" 3 0
private def zero : Scores := fun _ => 0
private def turnup : Card := ⟨7,1⟩

/-- The two fixtures differ in seat 1's opening card. -/
private def hands (first : Held) : Hands := fun p =>
  if p then [lead,card "p0c1" 2 3,card "p0c2" 0 2]
  else [first,card "p1c1" 1 1,card "p1c2" 0 0]

private def pendingDeal := deal false zero turnup (hands (card "p1c0" 9 3))
private def acceptedDeal := deal false zero turnup (hands (card "p1c0" 3 3))

private theorem pendingDeal_valid : Valid pendingDeal := by
  apply deal_valid
  · intro p; cases p <;> decide
  · intro p; cases p <;> rfl
  · decide

private theorem acceptedDeal_valid : Valid acceptedDeal := by
  apply deal_valid
  · intro p; cases p <;> decide
  · intro p; cases p <;> rfl
  · decide

/-- The old re-raise fixture asks seat 0 to bid again after playing the
opening card, even though seat 1 is now entitled to play or raise. -/
def oldPending : Hand :=
  { (pendingDeal.put true lead false) with stake := .nine, phase := .pending ⟨true,.nine,.twelve⟩, last := some true }

def correctedPending : Hand :=
  { oldPending with phase := .pending ⟨false,.nine,.twelve⟩, last := some false }

theorem old_pending_wrong_actor :
    oldPending.cardTurn = false ∧ pendingSeat oldPending.cardTurn oldPending.stake .nine = false ∧
    oldPending.phase = .pending ⟨true,.nine,.twelve⟩ := by
  decide

theorem old_pending_rejected : restore ⟨oldPending,true,some false,none⟩ = .error .invalidState := by
  rfl

/-- The actual JSON fixture omitted last_raised_by; normalization infers
the pending proposer before rejecting the impossible actor. -/
theorem old_pending_raw_rejected :
    restore ⟨{ oldPending with last := none },true,some false,none⟩ = .error .invalidState := by
  rfl

/-- No actual sequence of legal engine actions from a legal deal produces
the historical fixture as originally written. -/
theorem old_pending_unreachable : ¬ Dealt oldPending := by
  rintro ⟨d,s,t,cs,_,v,path⟩
  have valid := path.valid v
  have terms := valid.status.result
  change champion oldPending.score = none ∧ oldPending.liveTerms = true ∧ oldPending.verdict = none at terms
  exact (by decide : oldPending.liveTerms ≠ true) terms.2.1

/-- A witness to the corrected fixture: seat 0 raises to 3, seat 1 counters
to 6, seat 0 counters to 9, seat 1 accepts, seat 0 plays the recorded seven,
and seat 1 opens a new offer at 12. -/
theorem corrected_pending_path : Trace pendingDeal correctedPending 6 := by
  let h1 := pendingDeal.offered true .one .three
  let h2 := pendingDeal.offered false .three .six
  let h3 := pendingDeal.offered true .six .nine
  let h4 : Hand := { pendingDeal with stake := .nine, last := some true }
  let h5 := h4.put true lead false
  have s1 : pendingDeal.step true (.raiseTo 3) = .ok h1 := by rfl
  have s2 : h1.step false (.raiseTo 6) = .ok h2 := by rfl
  have s3 : h2.step true (.raiseTo 9) = .ok h3 := by rfl
  have s4 : h3.step false .acceptRaise = .ok h4 := by rfl
  have s5 : h4.step true (.card "p0c0" false) = .ok h5 := by rfl
  have s6 : h5.step false (.raiseTo 12) = .ok correctedPending := by rfl
  exact .cons s1 (.cons s2 (.cons s3 (.cons s4 (.cons s5 (.cons s6 (.nil _))))))

theorem corrected_pending_accepted :
    restore ⟨correctedPending,true,some true,none⟩ = .ok correctedPending := by
  exact live_roundtrip (valid_trace corrected_pending_path pendingDeal_valid) (p := true) rfl

theorem corrected_pending_raw_accepted :
    restore ⟨{ correctedPending with last := none },true,some true,none⟩ = .ok correctedPending := by
  have valid := valid_trace corrected_pending_path pendingDeal_valid
  have norm : ({ correctedPending with last := none }).normalize = correctedPending.normalize := rfl
  rw [normalize_live valid (p := true) rfl] at norm
  exact restored.mpr ⟨norm.symm,valid,rfl,rfl,rfl,by decide⟩

theorem corrected_pending_no_counteroffer :
    correctedPending.step true (.raiseTo 12) = .error .cannotRaise := by rfl

theorem corrected_pending_reachable : Dealt correctedPending :=
  ⟨false,zero,turnup,_,rfl,pendingDeal_valid,6,corrected_pending_path⟩

/-- The old accepted-at-twelve fixture has the opening leader listed as
last raiser, although the four steps of the ladder must alternate seats. -/
def oldAccepted : Hand :=
  { acceptedDeal with stake := .twelve, last := some true }

def correctedAccepted : Hand :=
  { oldAccepted with last := some false }

theorem old_accepted_wrong_last :
    oldAccepted.cardTurn = true ∧ openingLast oldAccepted.cardTurn .twelve = some false := by
  decide

theorem old_accepted_rejected : restore ⟨oldAccepted,true,some true,none⟩ = .error .invalidState := by
  rfl

theorem old_accepted_unreachable : ¬ Dealt oldAccepted := by
  rintro ⟨d,s,t,cs,_,v,path⟩
  have valid := path.valid v
  have terms := valid.status.result
  change champion oldAccepted.score = none ∧ oldAccepted.liveTerms = true ∧ oldAccepted.verdict = none at terms
  exact (by decide : oldAccepted.liveTerms ≠ true) terms.2.1

/-- The corrected last raiser is seat 1: 0 bids 3, 1 bids 6, 0 bids 9,
1 bids 12, and 0 accepts without either player playing a card. -/
theorem corrected_accepted_path : Trace acceptedDeal correctedAccepted 5 := by
  let h1 := acceptedDeal.offered true .one .three
  let h2 := acceptedDeal.offered false .three .six
  let h3 := acceptedDeal.offered true .six .nine
  let h4 := acceptedDeal.offered false .nine .twelve
  have s1 : acceptedDeal.step true (.raiseTo 3) = .ok h1 := by rfl
  have s2 : h1.step false (.raiseTo 6) = .ok h2 := by rfl
  have s3 : h2.step true (.raiseTo 9) = .ok h3 := by rfl
  have s4 : h3.step false (.raiseTo 12) = .ok h4 := by rfl
  have s5 : h4.step true .acceptRaise = .ok correctedAccepted := by rfl
  exact .cons s1 (.cons s2 (.cons s3 (.cons s4 (.cons s5 (.nil _)))))

theorem corrected_accepted_restore :
    restore ⟨correctedAccepted,true,some true,none⟩ = .ok correctedAccepted := by
  rfl

theorem corrected_accepted_no_raise :
    correctedAccepted.step true (.raiseTo 3) = .error .cannotRaise := by rfl

theorem corrected_accepted_menu :
    Action.raiseTo 3 ∉ correctedAccepted.legal true ∧
    Action.card "p0c0" false ∈ correctedAccepted.legal true ∧
    Action.card "p0c1" false ∈ correctedAccepted.legal true ∧
    Action.card "p0c2" false ∈ correctedAccepted.legal true := by
  decide

theorem corrected_accepted_reachable : Dealt correctedAccepted :=
  ⟨false,zero,turnup,_,rfl,acceptedDeal_valid,5,corrected_accepted_path⟩

end Truco.Engine.OpeningEvidence
