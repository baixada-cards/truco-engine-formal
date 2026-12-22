import Truco.RustExtracted
import Truco.Resolution

/-! Kernel-checked equivalence for the source-linked pure Rust rules fragment.
The translation boundary and instructions to check the Rust source are in
rust_extract.py. Player values here represent valid Rust Player values 0, 1. -/
namespace Truco.RustEquivalence

open Engine

private theorem rank_index : ∀ r : Rank, RustExtracted.rankIndex r = r.val := by decide

private theorem next_rank : ∀ r : Rank, RustExtracted.nextRank r = wild r := by decide

private theorem suit_strength : ∀ s : Suit, RustExtracted.suitStrength s = s.val := by decide

theorem compare_face_up (t : Rank) (a b : Card) :
    RustExtracted.compareFaceUp t a b = compareFaces t a b := by
  by_cases ha : a.rank = wild t <;> by_cases hb : b.rank = wild t <;>
    simp [RustExtracted.compareFaceUp, RustExtracted.isManilha, next_rank,
      rank_index, suit_strength, compareFaces, ha, hb]

/-- All valid seats, both visibilities, every turnup rank and both card faces.
The card identities and turnup suit are unexamined by either function. -/
theorem compare_plays (t : Rank) (a b : Play) :
    RustExtracted.compare t a b = comparePlays t a b := by
  unfold RustExtracted.compare comparePlays
  cases da : a.down <;> cases db : b.down
  · simp [da, db, compare_face_up, face_order]
    cases compareFaces t a.card.face b.card.face <;> rfl
  · simp [da, db, trick, visible]
  · simp [da, db, trick, visible]
  · simp [da, db, trick, visible]

private theorem casesWinner (r : Option Seat) :
    r = none ∨ r = some false ∨ r = some true := by
  cases r with
  | none => simp
  | some p => cases p <;> simp

/-- The Rust scorecard routine and Lean hand verdict agree up to three rounds.
This includes every possible sequence of valid seat winners or ties, even an
unreachable round history. No game-state or reachability premise is needed. -/
theorem hand_winner (first : Seat) (rounds : List (Option Seat)) (bound : rounds.length ≤ 3) :
    RustExtracted.winner first rounds = outcome first rounds := by
  match rounds with
  | [] => cases first <;> decide
  | [a] => rcases casesWinner a with rfl|rfl|rfl <;> cases first <;> decide
  | [a,b] =>
    rcases casesWinner a with rfl|rfl|rfl <;>
      rcases casesWinner b with rfl|rfl|rfl <;> cases first <;> decide
  | [a,b,c] =>
    rcases casesWinner a with rfl|rfl|rfl <;>
      rcases casesWinner b with rfl|rfl|rfl <;>
      rcases casesWinner c with rfl|rfl|rfl <;> cases first <;> decide
  | _::_::_::_::_ => simp at bound

/-- The restricted Player encoding covers exactly the valid seats 0 and 1. -/
theorem other_player (p : Seat) : RustExtracted.otherPlayer p = !p := by
  cases p <;> rfl

theorem eleven_trigger (s : Scores) : RustExtracted.eleven s = Engine.eleven s := by
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp [RustExtracted.eleven, Engine.eleven, a, b, beq_false_of_ne]

theorem both_eleven (s : Scores) : RustExtracted.bothEleven s = true ↔
    s true = 11 ∧ s false = 11 := by
  simp [RustExtracted.bothEleven]

theorem starting_value (d : Seat) (s : Scores) (t : Card) (cards : Hands) :
    RustExtracted.startingValue s = (deal d s t cards).stake.points := by
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp [RustExtracted.startingValue, RustExtracted.bothEleven, deal, a, b, Stake.points]

theorem eleven_decision (s : Scores) : RustExtracted.decisionPlayer s = chooser s := by
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp [RustExtracted.decisionPlayer, chooser, a, b]

theorem score_winner (s : Scores) : RustExtracted.scoreWinner s = champion s := by
  by_cases a : 12 ≤ s true <;> by_cases b : 12 ≤ s false <;>
    simp [RustExtracted.scoreWinner, champion, a, b]

theorem next_raise (k : Stake) : RustExtracted.nextRaise k.points = k.next.map Stake.points := by
  cases k <;> decide


/-- The Rust routine also rejects every non-escalatable numeric stake. -/
theorem no_next_raise (n : Nat) (h : n ≠ 1 ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 9) :
    RustExtracted.nextRaise n = none := by
  rcases h with ⟨a,b,c,d⟩
  have a1 := Ne.symm a
  have b1 := Ne.symm b
  have c1 := Ne.symm c
  have d1 := Ne.symm d
  by_cases e : n = 12
  · subst n; decide
  · have e1 := Ne.symm e
    simp [RustExtracted.nextRaise, RustExtracted.raiseLadder, List.idxOf?, List.findIdx?,
      List.findIdx?.go, a1, b1, c1, d1, e1]

theorem expected_leader (h : Hand) : RustExtracted.expectedLeader h.dealer h.rounds = h.leader := by
  unfold RustExtracted.expectedLeader Hand.leader
  cases h.rounds.getLast? <;> simp [other_player, Round.next]

theorem first_leader (d : Seat) (rounds : List Round)
    (h : ∀ r, rounds.head? = some r → r.leader = !d) :
    RustExtracted.firstLeader d rounds = !d := by
  unfold RustExtracted.firstLeader
  cases e : rounds.head? with
  | none => simp [other_player]
  | some r => simp [h r e]


/-- The first leader used by the Rust scorecard is exactly Lean's original
leader when the round chain is consistent, including empty histories. -/
theorem first_leader_consistent (h : Hand)
    (v : consistent h.turnup.rank (!h.dealer) h.rounds = true) :
    RustExtracted.firstLeader h.dealer h.rounds = !h.dealer := by
  apply first_leader
  intro r hr
  cases e : h.rounds with
  | nil => simp [e] at hr
  | cons a as =>
    simp [e] at hr
    subst r
    simp only [e, consistent, Bool.and_eq_true, beq_iff_eq] at v
    exact v.1.1

/-- Connect the source-linked scorecard, including its cached original leader,
to the Lean hand's verdict on every valid history. -/
theorem hand_verdict (h : Hand) (v : Valid h) :
    RustExtracted.winner (RustExtracted.firstLeader h.dealer h.rounds)
      (h.rounds.map Round.winner) = h.verdict := by
  rw [first_leader_consistent h v.board.chain, hand_winner]
  · rfl
  · simp only [List.length_map]
    have := v.count true
    unfold Hand.count at this
    omega

/-- Rust `u8::saturating_add` is modeled by the inner min 255. The game's
smaller cap makes it redundant even for arbitrary natural numbers. -/
theorem score_award (s : Scores) (p : Seat) (points : Nat) :
    RustExtracted.awardScore s p points = replace s p (min 12 (s p + points)) := by
  funext q
  cases p <;> cases q <;> simp [RustExtracted.awardScore, replace] <;> omega

theorem close_score (h : Hand) (p : Seat) (k : Stake) :
    RustExtracted.awardScore h.score p k.points = (h.close p k).score := by
  exact score_award h.score p k.points

end Truco.RustEquivalence
