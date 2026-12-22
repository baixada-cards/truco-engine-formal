import Truco.RustBiddingExtracted
import Truco.ValidatorEquivalence

namespace Truco.RustBiddingEquivalence
open Engine RustExtracted RustEquivalence

/-- In the ordinary-turn computation, the input's current leader has already
been matched to the leader derived from validated round metadata. -/
theorem ordinary_turn (h : Hand) : RustBiddingExtracted.ordinaryTurn h = RustTransitionModel.ordinaryTurn h := by
  cases ld : h.lead <;> simp [RustBiddingExtracted.ordinaryTurn,RustTransitionModel.ordinaryTurn,ld]

theorem pending_loop (value : Nat) (bidder : Seat) (fuel : Nat) :
    RustBiddingExtracted.offerLoop value bidder fuel = RustExtracted.offerLoop value bidder fuel := by
  induction fuel generalizing value bidder with
  | zero => rfl
  | succ fuel ih =>
    simp only [RustBiddingExtracted.offerLoop,RustExtracted.offerLoop]
    cases nextRaise value <;> simp [ih]


/-- The extracted four-edge fuel cannot truncate the source while-loop on a
validated ladder stake. Additional iterations produce the same offers. -/
theorem loop_stable (k : Stake) (actor : Seat) (extra : Nat) :
    RustBiddingExtracted.offerLoop k.points actor (extra + 4) =
      RustBiddingExtracted.offerLoop k.points actor 4 := by
  rw [pending_loop,pending_loop,offer_loop_stable]

theorem pending_offers (value : Nat) (last : Option Seat) (actor : Seat) :
    RustBiddingExtracted.pendingOffers value last actor = RustExtracted.pendingOffers value last actor := by
  simp [RustBiddingExtracted.pendingOffers,RustExtracted.pendingOffers,pending_loop]

theorem accepted (h : Hand) (allowed : Bool) :
    RustBiddingExtracted.accepted h allowed = RustValidator.accepted h allowed := by
  unfold RustBiddingExtracted.accepted RustValidator.accepted RustEquivalence.acceptedRaisers
  cases s : h.stake <;> cases allowed <;>
    cases rs : h.rounds <;> cases ld : h.lead <;>
    simp [s,rs,ld,Stake.points,Hand.unplayed,openingLast,stakeIndex,
      RustTransitionModel.ordinaryTurn,RustTransitionModel.ordinaryLeader,other_player] <;> decide


/-- The surrounding live validator checks these facts before invoking the Rust
bidding search. The pending and decision cases cannot omit them. -/
def priorLiveChecks (h : Hand) : Prop :=
  match h.phase with
  | .decision p => RustExtracted.decisionPlayer h.score = some p ∧ h.stake = .one ∧
    h.last = none ∧ h.rounds = [] ∧ h.lead = none
  | .pending o => RustExtracted.eleven h.score = false ∧ h.last = some o.bySeat ∧
    RustExtracted.nextRaise o.previous.points = some o.target.points
  | .play => True
  | .done _ => False

theorem live (h : Hand) : RustBiddingExtracted.live h = true ∧ priorLiveChecks h ↔
    RustValidator.liveBidding h := by
  cases ph : h.phase with
  | done p => simp [priorLiveChecks,RustValidator.liveBidding,ph]
  | decision p => simp [RustBiddingExtracted.live,priorLiveChecks,RustValidator.liveBidding,ph]
  | play =>
    simp [RustBiddingExtracted.live,priorLiveChecks,RustValidator.liveBidding,ph,accepted,
      List.any_eq_true,beq_iff_eq]
  | pending o =>
    by_cases e : RustExtracted.eleven h.score <;>
      simp [RustBiddingExtracted.live,priorLiveChecks,RustValidator.liveBidding,ph,accepted,e,
        List.any_eq_true,List.contains_iff_mem,RustValidator.offer,ordinary_turn,pending_offers,beq_iff_eq,
        and_assoc,and_left_comm,and_comm]

theorem live_terms (h : Hand) : RustBiddingExtracted.live h = true ∧ priorLiveChecks h ↔
    h.liveTerms = true := (live h).trans (RustValidator.live_bidding h)


private theorem points_one (k : Stake) : k.points = 1 ↔ k = .one := by
  cases k <;> decide

private theorem terminal_if (k : Stake) (w : Seat) :
    (if k.points ≠ 1 then some w else none) = (if k = .one then none else some w) := by
  cases k <;> cases w <;> decide

private theorem isSome_false (o : Option Seat) : o.isSome = false ↔ o = none := by
  cases o <;> simp

theorem finished (h : Hand) (w : Seat) : RustBiddingExtracted.finished h w = true ↔
    RustValidator.finishedBidding h w := by
  unfold RustBiddingExtracted.finished RustValidator.finishedBidding
  by_cases loser : h.score (!w) < 12
  · have notHigh : ¬ 12 ≤ h.score (!w) := by omega
    have orig : winner (firstLeader h.dealer h.rounds) (h.rounds.map Round.winner) = RustValidator.originalWinner h h.rounds := rfl
    simp only [if_neg notHigh,loser,true_and,List.any_eq_true,List.mem_range,Bool.or_eq_true,
      Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',accepted,ordinary_turn,pending_offers,other_player,
      isSome_false,points_one,terminal_if,orig]
    constructor
    · rintro ⟨prior,low,dec | ⟨last,mem,direct | pending⟩⟩
      · rcases dec with ⟨⟨⟨⟨⟨none,rs⟩,ld⟩,player⟩,stake⟩,award⟩
        exact .inr (.inr (.inr ⟨none,by simp [Hand.unplayed,rs,ld],stake,prior,low,player,award⟩))
      · rcases direct with ⟨⟨direct,lastEq⟩,award⟩
        subst last
        have d : RustValidator.direct h w := by
          rcases direct with yes|no
          · exact .inl yes
          · exact .inr (Ne.symm no)
        cases e : RustExtracted.eleven (replace h.score w prior) with
        | false => exact .inl ⟨d,by simpa [e] using mem,prior,low,e,award⟩
        | true => exact .inr (.inr (.inl ⟨d,by simpa [e] using mem,prior,low,e,award⟩))
      · rcases pending with ⟨⟨none,ordinary⟩,item,itemMem,⟨bidder,terminal⟩,award⟩
        obtain ⟨prev,target,seat,eq,step⟩ := RustValidator.offer_output_typed h.stake last (RustTransitionModel.ordinaryTurn h) item itemMem
        subst item
        change seat = w at bidder
        subst seat
        exact .inr (.inl ⟨none,prev,target,step,⟨last,by simpa [ordinary] using mem,itemMem⟩,terminal,prior,low,ordinary,award⟩)
    · rintro (d|f|s|e)
      · obtain ⟨direct,mem,prior,low,ordinary,award⟩ := d
        have d' : (RustValidator.originalWinner h h.rounds).isSome = true ∨ RustTransitionModel.ordinaryTurn h ≠ w := by
          rcases direct with yes|no
          · exact .inl yes
          · exact .inr (Ne.symm no)
        exact ⟨prior,low,.inr ⟨h.last,by simpa [ordinary] using mem,.inl ⟨⟨d',rfl⟩,award⟩⟩⟩
      · obtain ⟨none,prev,target,step,⟨last,mem,offer⟩,terminal,prior,low,ordinary,award⟩ := f
        exact ⟨prior,low,.inr ⟨last,by simpa [ordinary] using mem,.inr ⟨⟨none,ordinary⟩,
          (prev.points,target.points,w),offer,⟨rfl,terminal⟩,award⟩⟩⟩
      · obtain ⟨direct,mem,prior,low,special,award⟩ := s
        have d' : (RustValidator.originalWinner h h.rounds).isSome = true ∨ RustTransitionModel.ordinaryTurn h ≠ w := by
          rcases direct with yes|no
          · exact .inl yes
          · exact .inr (Ne.symm no)
        exact ⟨prior,low,.inr ⟨h.last,by simpa [special] using mem,.inl ⟨⟨d',rfl⟩,award⟩⟩⟩
      · obtain ⟨none,unplayed,stake,prior,low,player,award⟩ := e
        have ⟨rs,ld⟩ : h.rounds.isEmpty = true ∧ h.lead.isNone = true := by simpa [Hand.unplayed] using unplayed
        exact ⟨prior,low,.inl ⟨⟨⟨⟨⟨none,rs⟩,ld⟩,player⟩,stake⟩,award⟩⟩
  · have high : 12 ≤ h.score (!w) := by omega
    simp [high,loser]


/-- The mechanically extracted finite Rust prior-score search has exactly the
terminal arithmetic meaning previously proved for the reviewed validator. -/
theorem finished_terms (h : Hand) (w : Seat) (bound : h.score w ≤ 12)
    (verdict : RustValidator.originalWinner h h.rounds = h.verdict)
    (norm : h.stake = .one → h.last = none) :
    RustBiddingExtracted.finished h w = true ↔
      h.score (!w) < 12 ∧ h.stake.points ≤ h.score w ∧ h.finishedHistory w = true :=
  (finished h w).trans (RustValidator.finished_bidding h w bound verdict norm)

end Truco.RustBiddingEquivalence
