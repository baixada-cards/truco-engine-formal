import Truco.RustOffers
import Truco.ScoreWitness
import Truco.RustTransitionEquivalence

/-! A checked model of the candidate Rust semantic validator on normalized,
well-typed snapshots. The independent Rust tests below retain the bounded
prior-score search and the computed lists of accepted and pending bidders. -/
namespace Truco.RustValidator
open Engine RustExtracted RustEquivalence

private theorem ordinary_turn_eq (h : Hand) : RustTransitionModel.ordinaryTurn h = h.cardTurn := by
  unfold RustTransitionModel.ordinaryTurn RustTransitionModel.ordinaryLeader Hand.cardTurn
  cases h.lead <;> simp [expected_leader,other_player]

/-- Models accepted_raisers with the special-hand case included. -/
def accepted (h : Hand) (raisesAllowed : Bool) : List (Option Seat) :=
  if raisesAllowed then acceptedRaisers h.unplayed h.stake (RustTransitionModel.ordinaryTurn h)
  else if h.stake == .three then [none] else []

/-- Existential form of the iterator over accepted raisers and pending offers. -/
def offer (h : Hand) (last : Option Seat) (prev target : Stake) (bidder : Seat) : Prop :=
  (prev.points,target.points,bidder) ∈ pendingOffers h.stake.points last (RustTransitionModel.ordinaryTurn h)

-- On a valid typed input, the live decision branch returns true only after the
-- outer validator has checked its start-of-hand conditions. These checks are
-- retained explicitly here.
def liveBidding (h : Hand) : Prop :=
  match h.phase with
  | .decision p => RustExtracted.decisionPlayer h.score = some p ∧ h.stake = .one ∧
    h.last = none ∧ h.rounds = [] ∧ h.lead = none
  | .pending o => RustExtracted.eleven h.score = false ∧ h.last = some o.bySeat ∧
    RustExtracted.nextRaise o.previous.points = some o.target.points ∧
    ∃ last ∈ accepted h true, offer h last o.previous o.target o.bySeat
  | .play => h.last ∈ accepted h (!RustExtracted.eleven h.score)
  | .done _ => False

/-- The Rust loop tries every possible prior winner score, leaving the losing
score untouched. `special` selects the branch used to validate bids. -/
def awardSearch (h : Hand) (w : Seat) (k : Stake) (special : Bool) : Prop :=
  ∃ prior : Nat, prior < 12 ∧
    RustExtracted.eleven (replace h.score w prior) = special ∧
    min 12 (prior + k.points) = h.score w

/-- The distinct pre-play fold from an eleven-point decision. -/
def elevenDecisionSearch (h : Hand) (w : Seat) : Prop :=
  ∃ prior : Nat, prior < 12 ∧
    RustExtracted.decisionPlayer (replace h.score w prior) = some (!w) ∧
    min 12 (prior + 1) = h.score w

/-- The numeric imperative offer loop never produces an out-of-ladder pair.
This justifies representing its output by two `Stake`s in the terminal check. -/
private theorem loop_output_typed (base : Stake) (actor : Seat) (fuel : Nat) :
    ∀ item ∈ offerLoop base.points actor fuel,
      ∃ prev target bidder, item = (Stake.points prev, Stake.points target, bidder) ∧ prev.next = some target := by
  induction fuel generalizing base actor with
  | zero => simp [offerLoop]
  | succ fuel ih =>
    intro item mem
    rw [offerLoop,next_raise] at mem
    cases step : base.next with
    | none => simp [step] at mem
    | some target =>
      simp [step] at mem
      rcases mem with rfl | rest
      · exact ⟨base,target,actor,rfl,step⟩
      · exact ih target (otherPlayer actor) item rest

theorem offer_output_typed (base : Stake) (last : Option Seat) (actor : Seat) :
    ∀ item ∈ pendingOffers base.points last actor,
      ∃ prev target bidder, item = (Stake.points prev, Stake.points target, bidder) ∧ prev.next = some target := by
  by_cases same : last = some actor
  · simp [pendingOffers,same]
  · simpa [pendingOffers,same] using loop_output_typed base actor 4

def originalWinner (h : Hand) (rounds : List Round) : Option Seat :=
  RustExtracted.winner (RustExtracted.firstLeader h.dealer h.rounds) (rounds.map Round.winner)

/-- The two direct terminal actions checked by Rust for every possible prior
score: final card resolution, or concession by the ordinary card actor. -/
def direct (h : Hand) (w : Seat) : Prop := (originalWinner h h.rounds).isSome = true ∨ w ≠ RustTransitionModel.ordinaryTurn h

/-- Ordinary pending folds use Rust's unanswered offer sequence. `next` is
included because every produced offer is a successive ladder pair. -/
def pendingTerminal (h : Hand) (w : Seat) : Prop :=
  ∃ prev target : Stake, prev.next = some target ∧
    (∃ last ∈ accepted h true, offer h last prev target w) ∧
    (if h.stake = .one then none else some w) = h.last ∧
    awardSearch h w prev false

/-- Existential form of the candidate Rust finished-bidding loop. -/
def finishedBidding (h : Hand) (w : Seat) : Prop :=
  h.score (!w) < 12 ∧
  ((direct h w ∧ h.last ∈ accepted h true ∧ awardSearch h w h.stake false) ∨
    (originalWinner h h.rounds = none ∧ pendingTerminal h w) ∨
    (direct h w ∧ h.last ∈ accepted h false ∧ awardSearch h w h.stake true) ∨
    (originalWinner h h.rounds = none ∧ h.unplayed = true ∧ h.stake = .one ∧ elevenDecisionSearch h w))

private theorem stake_points_inj {a b : Stake} (eq : a.points = b.points) : a = b := by
  cases a <;> cases b <;> simp_all [Stake.points]

private theorem next_points (a b : Stake) : RustExtracted.nextRaise a.points = some b.points ↔ a.next = some b := by
  rw [next_raise]
  cases e : a.next with
  | none => simp
  | some c => simp [stake_points_inj,show (c.points = b.points) ↔ c = b from ⟨stake_points_inj,congrArg Stake.points⟩]

private theorem accepted_ordinary (empty : Bool) (k : Stake) (actor : Seat) (last : Option Seat) :
    last ∈ acceptedRaisers empty k actor ↔
      (if k = .one then last = none else last.isSome = true ∧ (empty = false ∨ last = openingLast actor k)) := by
  cases empty <;> cases k <;> cases actor <;> cases last <;> simp [acceptedRaisers,openingLast,stakeIndex] <;> rename_i p <;> cases p <;> decide

theorem live_bidding (h : Hand) : liveBidding h ↔ h.liveTerms = true := by
  cases phase : h.phase with
  | done p => simp [liveBidding,Hand.liveTerms,phase]
  | decision p => simp [liveBidding,Hand.liveTerms,phase,eleven_decision,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Option.isNone_iff_eq_none,and_assoc]
  | pending o =>
    rw [live_pending h o phase]
    simp [liveBidding,phase,accepted,offer,eleven_trigger,next_points,ordinary_turn_eq]
  | play =>
    cases e : Engine.eleven h.score <;> simp [liveBidding,phase,accepted,eleven_trigger,e,Hand.liveTerms,accepted_ordinary,Hand.openingAccepted,Bool.or_eq_true_iff,Bool.not_eq_true',ordinary_turn_eq]

private theorem award_ordinary (h : Hand) (w : Seat) (k : Stake) (loser : h.score (!w) < 12) :
    awardSearch h w k false ↔ h.score (!w) < 11 ∧ ∃ prior, prior < 11 ∧ min 12 (prior + k.points) = h.score w := by
  unfold awardSearch
  constructor
  · rintro ⟨prior,low,ordinary,award⟩
    have ne : h.score (!w) ≠ 11 ∧ prior ≠ 11 := by
      rw [eleven_trigger] at ordinary
      cases w <;> simp_all [Engine.eleven,replace,and_comm]
    exact ⟨by omega,prior,by omega,award⟩
  · rintro ⟨other,prior,low,award⟩
    refine ⟨prior,by omega,?_,award⟩
    rw [eleven_trigger]
    cases w <;> simp [Engine.eleven,replace] at * <;> omega

private theorem award_special (h : Hand) (w : Seat) (k : Stake) :
    awardSearch h w k true ↔
      ∃ prior, prior < 12 ∧ (h.score (!w) = 11 ∨ prior = 11) ∧ min 12 (prior + k.points) = h.score w := by
  unfold awardSearch
  simp only [eleven_trigger,Engine.eleven,Bool.or_eq_true_iff,beq_iff_eq]
  cases w <;> simp [replace,or_comm]

private theorem award_decision (h : Hand) (w : Seat) :
    elevenDecisionSearch h w ↔
      ∃ prior, prior < 11 ∧ h.score (!w) = 11 ∧ min 12 (prior + 1) = h.score w := by
  unfold elevenDecisionSearch
  constructor
  · rintro ⟨prior,low,decision,award⟩
    rw [eleven_decision] at decision
    have facts : h.score (!w) = 11 ∧ prior ≠ 11 := by
      cases w <;> simp [chooser,replace] at decision ⊢ <;> split at decision <;> simp_all
    exact ⟨prior,by omega,facts.1,award⟩
  · rintro ⟨prior,low,other,award⟩
    refine ⟨prior,by omega,?_,award⟩
    rw [eleven_decision]
    have ne : prior ≠ 11 := by omega
    cases w <;> simp_all [chooser,replace]

private theorem accepted_terminal (h : Hand) (norm : h.stake = .one → h.last = none) :
    h.last ∈ accepted h true ↔ h.terminalAccepted = true := by
  simp [accepted,accepted_ordinary,ordinary_turn_eq,Hand.terminalAccepted,Hand.openingAccepted,Bool.or_eq_true_iff,Bool.not_eq_true',ordinary_turn_eq]
  by_cases k : h.stake = .one <;> simp [k,norm]

private theorem accepted_special (h : Hand) :
    h.last ∈ accepted h false ↔ h.stake = .three ∧ h.last = none := by
  by_cases k : h.stake = .three <;> simp [accepted,k]

private theorem accepted_can_start (empty : Bool) (k : Stake) (actor : Seat) :
    (∃ last ∈ acceptedRaisers empty k actor, last ≠ some actor) ↔ (!empty || stakeIndex k % 2 == 0) = true := by
  cases empty <;> cases k <;> cases actor <;> simp [acceptedRaisers,openingLast,stakeIndex]

private theorem can_offer (h : Hand) (prev target : Stake) (w : Seat) (step : prev.next = some target) :
    (∃ last ∈ accepted h true, offer h last prev target w) ↔
      h.openingBidAllowed = true ∧ h.stake.points ≤ prev.points ∧ w = pendingSeat h.cardTurn h.stake prev := by
  simp only [accepted,Bool.true_eq,↓reduceIte,offer,ordinary_turn_eq,pending_offers _ _ _ _ _ _ step]
  unfold Hand.openingBidAllowed
  rw [← accepted_can_start h.unplayed h.stake h.cardTurn]
  constructor
  · rintro ⟨last,mem,ne,le,bidder⟩; exact ⟨⟨last,mem,ne⟩,le,bidder⟩
  · rintro ⟨⟨last,mem,ne⟩,le,bidder⟩; exact ⟨last,mem,ne,le,bidder⟩

private theorem fold_search (h : Hand) (w : Seat) (loser : h.score (!w) < 12)
    (bound : h.score w ≤ 12) (norm : h.stake = .one → h.last = none) :
    pendingTerminal h w ↔ ([.one,.three,.six,.nine] : List Stake).any (h.terminalFold w) = true := by
  have award (k : Stake) : awardSearch h w k false ↔ h.ordinaryAward w k = true :=
    (award_ordinary h w k loser).trans (ordinaryAward_iff h w k bound).symm
  have last : (if h.stake = .one then none else some w) = h.last ↔ h.stake = .one ∨ h.last = some w := by
    by_cases k : h.stake = .one
    · simp [k,norm k]
    · simp [k,eq_comm]
  constructor
  · rintro ⟨prev,target,step,offers,lastEq,score⟩
    obtain ⟨allowed,le,bidder⟩ := (can_offer _ _ _ _ step).mp offers
    have mem : prev ∈ ([.one,.three,.six,.nine] : List Stake) := by cases prev <;> simp_all [Stake.next]
    apply List.any_eq_true.mpr
    refine ⟨prev,mem,?_⟩
    simp only [Hand.terminalFold,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true_iff]
    exact ⟨⟨⟨⟨⟨le,by simp [step]⟩,bidder⟩,allowed⟩,last.mp lastEq⟩,(award prev).mp score⟩
  · intro fold
    obtain ⟨prev,_,ok⟩ := List.any_eq_true.mp fold
    simp only [Hand.terminalFold,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨⟨le,next⟩,bidder⟩,allowed⟩,lastEq⟩,score⟩ := ok
    cases step : prev.next with
    | none => simp [step] at next
    | some target =>
      exact ⟨prev,target,step,(can_offer _ _ _ _ step).mpr ⟨allowed,le,bidder⟩,last.mpr lastEq,(award prev).mpr score⟩

private theorem direct_iff (h : Hand) (w : Seat) (verdict : originalWinner h h.rounds = h.verdict) : direct h w ↔ h.terminalDirect w = true := by
  have other : w ≠ h.cardTurn ↔ w = !h.cardTurn := by cases w <;> cases h.cardTurn <;> decide
  simp [direct,Hand.terminalDirect,Bool.or_eq_true_iff,other,ordinary_turn_eq,verdict]

private theorem unplayed_verdict (h : Hand) (u : h.unplayed = true) : h.verdict = none := by
  simp only [Hand.unplayed,Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at u
  simp [Hand.verdict,u.1,outcome]

/-- Equivalence of the bounded Rust score-and-bidding search and Lean's
terminal arithmetic predicate, on normalized hands with valid score bounds. -/
theorem finished_bidding (h : Hand) (w : Seat) (bound : h.score w ≤ 12)
    (verdict : originalWinner h h.rounds = h.verdict) (norm : h.stake = .one → h.last = none) :
    finishedBidding h w ↔ h.score (!w) < 12 ∧ h.stake.points ≤ h.score w ∧ h.finishedHistory w = true := by
  unfold finishedBidding
  rw [verdict]
  constructor
  · rintro ⟨loser,history⟩
    refine ⟨loser,?_,?_⟩
    · rcases history with d|f|s|e
      · obtain ⟨_,prior,_,eq⟩ := (award_ordinary h w h.stake loser).mp d.2.2
        have := stake_bound h.stake
        omega
      · obtain ⟨prev,target,step,offers,_,score⟩ := f.2
        obtain ⟨_,le,_⟩ := (can_offer _ _ _ _ step).mp offers
        obtain ⟨_,prior,_,eq⟩ := (award_ordinary h w prev loser).mp score
        have := stake_bound h.stake
        omega
      · have k := (accepted_special h).mp s.2.1
        obtain ⟨prior,_,_,eq⟩ := (award_special h w h.stake).mp s.2.2
        rw [k.1] at eq ⊢
        simp [Stake.points] at eq ⊢; omega
      · obtain ⟨prior,_,_,eq⟩ := (award_decision h w).mp e.2.2.2
        rw [e.2.2.1]; simp [Stake.points]; omega
    · simp only [Hand.finishedHistory,Bool.or_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      rcases history with d|f|s|e
      · have award := (ordinaryAward_iff h w h.stake bound).mpr ((award_ordinary h w h.stake loser).mp d.2.2)
        exact .inl (.inl (.inl ⟨⟨(direct_iff h w verdict).mp d.1,(accepted_terminal h norm).mp d.2.1⟩,award⟩))
      · exact .inl (.inl (.inr ⟨by simp [f.1],(fold_search h w loser bound norm).mp f.2⟩))
      · have k := (accepted_special h).mp s.2.1
        have score := s.2.2
        rw [k.1] at score
        have facts := (elevenAward_iff h.score w bound).mpr (by simpa [Stake.points] using (award_special h w .three).mp score)
        exact .inl (.inr ⟨⟨⟨⟨(direct_iff h w verdict).mp s.1,k.1⟩,by simp [k.2]⟩,facts.1⟩,facts.2⟩)
      · have facts := (elevenFoldAward_iff h.score w).mpr ((award_decision h w).mp e.2.2.2)
        exact .inr ⟨⟨⟨e.2.2.1,e.2.1⟩,facts.2.1⟩,facts.2.2⟩
  · rintro ⟨loser,positive,history⟩
    refine ⟨loser,?_⟩
    simp only [Hand.finishedHistory,Bool.or_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at history
    rcases history with ((d|f)|s)|e
    · exact .inl ⟨(direct_iff h w verdict).mpr d.1.1,(accepted_terminal h norm).mpr d.1.2,
        (award_ordinary h w h.stake loser).mpr ((ordinaryAward_iff h w h.stake bound).mp d.2)⟩
    · exact .inr (.inl ⟨Option.isNone_iff_eq_none.mp f.1,(fold_search h w loser bound norm).mpr f.2⟩)
    · have k := s.1.1.1.2
      refine .inr (.inr (.inl ⟨(direct_iff h w verdict).mpr s.1.1.1.1,
        (accepted_special h).mpr ⟨k,Option.isNone_iff_eq_none.mp s.1.1.2⟩,?_⟩))
      rw [k,award_special]
      simpa [Stake.points] using (elevenAward_iff h.score w bound).mp ⟨s.1.2,s.2⟩
    · have k := e.1.1.1
      have low : 1 ≤ h.score w := by simpa [k,Stake.points] using positive
      exact .inr (.inr (.inr ⟨unplayed_verdict h e.1.1.2,e.1.1.2,k,
        (award_decision h w).mpr ((elevenFoldAward_iff h.score w).mp ⟨low,e.1.2,e.2⟩)⟩))

/-! The remaining shared normalized-board checks. In the typed model a
`Hand` cannot encode an invalid seat, a non-ladder stake, simultaneous
pending decision and raise, or more than one current play. -/

def roundContent (turn : Rank) (r : Round) : Prop :=
  match r.plays with
  | [] => True
  | [a,b] => a.player = r.leader ∧ b.player ≠ a.player ∧ RustExtracted.compare turn a b = r.winner
  | _ => False

def chain (turn : Rank) (leader : Seat) : List Round → Prop
  | [] => True
  | r :: rest => r.leader = leader ∧ roundContent turn r ∧ chain turn (r.winner.getD r.leader) rest

def firstVisible (h : Hand) : Prop :=
  ∀ p ∈ (h.rounds.head?.map Round.plays).getD h.lead.toList, p.down = false

def physicalCards (h : Hand) : List Held :=
  h.hands true ++ h.hands false ++ (h.rounds.flatMap fun r => r.plays.map Play.card) ++ h.lead.toList.map Play.card

def countCheck (h : Hand) (p : Seat) : Prop :=
  let playedNow := if h.lead.map Play.player = some p then 1 else 0
  h.rounds.length + playedNow ≤ 3 ∧ (h.hands p).length = 3 - h.rounds.length - playedNow

def prefixCheck (h : Hand) : Prop := h.rounds.length = 3 → originalWinner h (h.rounds.take 2) = none

def boardChecks (h : Hand) : Prop :=
  h.rounds.length ≤ 3 ∧ chain h.turnup.rank (!h.dealer) h.rounds ∧
  firstVisible h ∧ (h.turnup :: (physicalCards h).map Held.face).Nodup ∧
  ((physicalCards h).map Held.id).Nodup ∧ (∀ p, countCheck h p) ∧ prefixCheck h ∧
  (∀ a ∈ h.lead.toList, a.player = RustExtracted.expectedLeader h.dealer h.rounds)

private theorem other_seat (a b : Seat) : a ≠ b ↔ a = !b := by cases a <;> cases b <;> decide

private theorem round_content (turn : Rank) (r : Round) (leader : Seat) (eq : r.leader = leader) :
    roundContent turn r ↔ (match r.plays with
      | [] => true
      | [a,b] => a.player == leader && b.player == !leader && comparePlays turn a b == r.winner
      | _ => false) = true := by
  cases r with
  | mk l w plays =>
    simp at eq; subst l
    cases plays with
    | nil => simp [roundContent]
    | cons a rest =>
      cases rest with
      | nil => simp [roundContent]
      | cons b rest =>
        cases rest with
        | nil => simp [roundContent,Bool.and_eq_true,beq_iff_eq,compare_plays,other_seat,and_assoc]; intro eq _; rw [eq]
        | cons c rest => simp [roundContent]

private theorem chain_iff (turn : Rank) (leader : Seat) (rs : List Round) :
    chain turn leader rs ↔ consistent turn leader rs = true := by
  induction rs generalizing leader with
  | nil => simp [chain,consistent]
  | cons r rs ih =>
    simp only [chain,consistent,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨eq,content,tail⟩
      exact ⟨⟨eq,(round_content _ _ _ eq).mp content⟩,(ih _).mp tail⟩
    · rintro ⟨⟨eq,content⟩,tail⟩
      exact ⟨eq,(round_content _ _ _ eq).mpr content,(ih _).mpr tail⟩

private theorem first_visible (h : Hand) : firstVisible h ↔ firstUp h.rounds h.lead = true := by
  cases rs : h.rounds <;> simp [firstVisible,firstUp,rs,List.all_eq_true]

private theorem physical_inventory (h : Hand) : physicalCards h = h.inventory := by
  simp [physicalCards,Hand.inventory,Hand.plays,List.map_append,List.map_flatMap,List.append_assoc]

private theorem count_check (h : Hand) (p : Seat) : countCheck h p ↔ h.count p = 3 := by
  unfold countCheck Hand.count
  split <;> omega

private theorem lead_check (h : Hand) :
    (∀ a ∈ h.lead.toList, a.player = RustExtracted.expectedLeader h.dealer h.rounds) ↔
      h.lead.all (·.player == h.leader) = true := by
  rw [expected_leader]
  cases lead : h.lead <;> simp

private theorem original_winner (h : Hand) (rounds : List Round)
    (chainOK : consistent h.turnup.rank (!h.dealer) h.rounds = true) (bound : rounds.length ≤ 3) :
    originalWinner h rounds = outcome (!h.dealer) (rounds.map Round.winner) := by
  unfold originalWinner
  rw [first_leader_consistent h chainOK,hand_winner]
  simpa using bound

private theorem prefix_check (h : Hand) (chainOK : consistent h.turnup.rank (!h.dealer) h.rounds = true)
    (bound : h.rounds.length ≤ 3) : prefixCheck h ↔
      outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none := by
  unfold prefixCheck
  rw [original_winner h _ chainOK (by simp; omega)]
  cases rs : h.rounds with
  | nil => simp [rs,outcome]
  | cons a rest =>
    cases rest with
    | nil => simp [rs,outcome]
    | cons b rest =>
      cases rest with
      | nil => simp [rs,outcome]
      | cons c rest =>
        have e : rest = [] := by simpa [rs] using bound
        subst rest
        simp [rs]

theorem board_checks (h : Hand) : boardChecks h ↔
    Board h ∧ (∀ p, h.count p = 3) ∧ h.distinct ∧
      outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none := by
  unfold boardChecks
  simp only [chain_iff,first_visible,physical_inventory,count_check,lead_check]
  constructor
  · rintro ⟨bound,chain,first,faces,ids,counts,earlier,lead⟩
    exact ⟨⟨chain,lead,first⟩,counts,⟨ids,faces⟩,(prefix_check h chain bound).mp earlier⟩
  · rintro ⟨board,counts,⟨ids,faces⟩,earlier⟩
    have bound : h.rounds.length ≤ 3 := by have c := counts true; unfold Hand.count at c; omega
    exact ⟨bound,board.chain,board.up,faces,ids,counts,(prefix_check h board.chain bound).mpr earlier,board.turn⟩

/-- The ordered Rust checks on the encoding of a normalized, typed hand.
The explicit leader, next player and winner correspond to export fields. -/
noncomputable def validateNormalized (h : Hand) (leader : Seat) (next winner : Option Seat) : Except Error Unit := by
  classical
  exact if ¬ boardChecks h ∨ ¬ (∀ p, h.score p ≤ 12) ∨ (h.score true = 12 ∧ h.score false = 12) then .error .invalidState
  else if leader ≠ RustExtracted.expectedLeader h.dealer h.rounds then .error .invalidState
  else match h.phase with
    | .done w =>
      if next = none ∧ (originalWinner h h.rounds).all (· == w) = true ∧
          ((originalWinner h h.rounds).isNone || h.lead.isNone) = true ∧
          finishedBidding h w ∧ winner = RustExtracted.scoreWinner h.score then .ok ()
      else .error .invalidState
    | _ =>
      if RustExtracted.scoreWinner h.score ≠ none ∨ ¬ liveBidding h then .error .invalidState
      else if originalWinner h h.rounds ≠ none then .error .handOver
      else if next ≠ RustTransitionModel.nextPlayer h ∨ winner ≠ RustExtracted.scoreWinner h.score then .error .invalidState
      else .ok ()

/-- The corresponding Lean hand-export checks, without raw normalization. -/
def checked (h : Hand) (leader : Seat) (next winner : Option Seat) : Except Error Unit := do
  unless leader == h.leader do throw .invalidState
  h.validate next
  unless winner == champion h.score do throw .invalidState

private theorem shared_shape (h : Hand) : boardChecks h ∧ (∀ p, h.score p ≤ 12) ↔
    h.shape = true ∧ outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none := by
  rw [board_checks,shape_iff]
  constructor
  · rintro ⟨⟨board,counts,unique,earlier⟩,bounds⟩; exact ⟨⟨board,bounds,counts,unique⟩,earlier⟩
  · rintro ⟨⟨board,bounds,counts,unique⟩,earlier⟩; exact ⟨⟨board,counts,unique,earlier⟩,bounds⟩

private theorem winner_from_shape (h : Hand) (sh : h.shape = true) : originalWinner h h.rounds = h.verdict := by
  obtain ⟨board,_,count,_⟩ := shape_iff.mp sh
  have bound : h.rounds.length ≤ 3 := by have c := count true; unfold Hand.count at c; omega
  exact original_winner h h.rounds board.chain bound

/-- Both validators return the same error or success, including the check for
an already-decided live hand. The premise expresses only clearing the stale
last-raiser field when normalizing a finished one-point hand. -/
theorem validate_normalized (h : Hand) (leader : Seat) (next winner : Option Seat)
    (norm : ∀ w, h.phase = .done w → h.stake = .one → h.last = none) :
    validateNormalized h leader next winner = checked h leader next winner := by
  classical
  unfold validateNormalized checked
  rw [expected_leader,score_winner,RustTransitionEquivalence.next_player]
  by_cases l : leader = h.leader
  · simp only [l,beq_self_eq_true,Bool.not_true,↓reduceIte,not_true_eq_false,or_false]
    by_cases sh : h.shape = true
    · obtain ⟨board,bounds,counts,unique⟩ := shape_iff.mp sh
      have dec := winner_from_shape h sh
      rw [dec]
      by_cases prior : outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none
      · have bc : boardChecks h := ((shared_shape h).mpr ⟨sh,prior⟩).1
        by_cases both : h.score true = 12 ∧ h.score false = 12
        · cases ph : h.phase <;> simp [bc,bounds,both,Hand.validate,sh,ph,Hand.finishedTerms,champion,Except.bind,Bind.bind,Except.pure,Pure.pure,throw,throwThe,MonadExceptOf.throw] <;> simp_all
          rename_i w
          cases w <;> simp_all
        · have noError : ¬ (¬ boardChecks h ∨ ¬ (∀ p, h.score p ≤ 12) ∨ (h.score true = 12 ∧ h.score false = 12)) := by simp [bc,bounds,both]
          simp only [if_neg noError,ne_eq,not_true_eq_false,↓reduceIte]
          cases ph : h.phase with
          | done w =>
            simp only [ph]
            rw [finished_bidding h w (bounds w) dec (norm w ph)]
            simp [Hand.validate,sh,ph,Hand.finishedTerms,prior,Except.bind,Bind.bind,Except.pure,Pure.pure,throw,throwThe,MonadExceptOf.throw,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
            by_cases n : next = none <;> by_cases v : h.verdict.all (· == w) = true <;>
              by_cases lead : (h.verdict.isNone || h.lead.isNone) = true <;>
              by_cases low : h.score (!w) < 12 <;> by_cases positive : h.stake.points ≤ h.score w <;>
              by_cases hist : h.finishedHistory w = true <;> by_cases win : winner = champion h.score <;> simp_all
            all_goals first
              | have bad : ¬ h.stake.points ≤ h.score w := by omega
                simp [bad]
              | have bad : ¬ h.score (!w) < 12 := by omega
                simp [bad]
          | play | decision | pending =>
            simp only [ph,live_bidding]
            simp [Hand.validate,sh,ph,prior,Except.bind,Bind.bind,Except.pure,Pure.pure,throw,throwThe,MonadExceptOf.throw,Bool.and_eq_true,beq_iff_eq]
            by_cases score : champion h.score = none <;> by_cases live : h.liveTerms = true <;>
              by_cases verdict : h.verdict = none <;> by_cases turn : next = h.actor <;>
              by_cases win : winner = champion h.score <;> simp_all [Option.isSome_iff_ne_none]
      · have bc : ¬ boardChecks h := fun bc => prior ((shared_shape h).mp ⟨bc,bounds⟩).2
        cases ph : h.phase <;>
          simp [bc,Hand.validate,sh,ph,prior,Hand.finishedTerms,Except.bind,Bind.bind,Except.pure,Pure.pure,throw,throwThe,MonadExceptOf.throw,Bool.and_eq_true,beq_iff_eq]
        all_goals split <;> simp_all
    · have bc : ¬ boardChecks h ∨ ¬ (∀ p, h.score p ≤ 12) := by
        by_cases b : boardChecks h
        · exact .inr (fun bounds => sh ((shared_shape h).mp ⟨b,bounds⟩).1)
        · exact .inl b
      have reject : ¬ boardChecks h ∨ (¬∀ p, h.score p ≤ 12) ∨ h.score true = 12 ∧ h.score false = 12 := by
        rcases bc with bc|bc
        · exact .inl bc
        · exact .inr (.inl bc)
      rw [if_pos reject]
      simp [Hand.validate,sh,Except.bind,Bind.bind,Except.pure,Pure.pure,throw,throwThe,MonadExceptOf.throw]
  · simp [l,beq_iff_eq,Except.bind,Bind.bind,Except.pure,Pure.pure,throw,throwThe,MonadExceptOf.throw]

end Truco.RustValidator
