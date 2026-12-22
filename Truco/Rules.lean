import Std

/-! Core rules for truco-2p-v1. All trick results use the perspective of
the original leader, even when the other player plays first on later tricks. -/
namespace Truco

abbrev Rank := Fin 10 -- 4 5 6 7 Q J K A 2 3
abbrev Suit := Fin 4  -- diamonds spades hearts clubs

structure Card where
  rank : Rank
  suit : Suit
  deriving DecidableEq, Repr

def wild (turn : Rank) : Rank := ⟨(turn.val + 1) % 10, by omega⟩

/-- Compact strength used in the no-raise payoff matrix. -/
def level (turn : Rank) (c : Card) : Nat :=
  if c.rank = wild turn then 9 + c.suit.val
  else if c.rank.val < (wild turn).val then c.rank.val else c.rank.val - 1

theorem plain_lt (t : Rank) (c : Card) (h : c.rank ≠ wild t) :
    level t c < 9 := by
  simp only [level, if_neg h]
  split <;> omega

theorem wild_beats_plain (t : Rank) (a b : Card)
    (ha : a.rank = wild t) (hb : b.rank ≠ wild t) :
    level t b < level t a := by
  have := plain_lt t b hb
  have h : level t a = 9 + a.suit.val := by simp [level, ha]
  omega

theorem plain_order (t : Rank) (a b : Card)
    (ha : a.rank ≠ wild t) (hb : b.rank ≠ wild t) :
    level t a < level t b ↔ a.rank.val < b.rank.val := by
  have h1 : a.rank.val ≠ (wild t).val := fun e => ha (Fin.ext e)
  have h2 : b.rank.val ≠ (wild t).val := fun e => hb (Fin.ext e)
  by_cases h3 : a.rank.val < (wild t).val <;>
    by_cases h4 : b.rank.val < (wild t).val <;>
    simp only [level, if_neg ha, if_neg hb, h3, h4, ↓reduceIte] <;> omega

theorem wild_order (t : Rank) (a b : Card)
    (ha : a.rank = wild t) (hb : b.rank = wild t) :
    level t a < level t b ↔ a.suit.val < b.suit.val := by
  simp [level, ha, hb]

/-- Zero represents the public back of any concealed card. -/
def visible (hidden : Bool) (n : Nat) := if hidden then 0 else n+1

theorem hidden_independent (a b : Nat) : visible true a = visible true b := rfl
theorem faceUp_beats_hidden (a b : Nat) : visible true a < visible false b := by
  simp [visible]

inductive Result where
  | win | tie | lose
  deriving DecidableEq, Repr

def trick (a b : Nat) : Result :=
  if a > b then .win else if a < b then .lose else .tie

/-- none means a third trick is needed. -/
def afterTwo : Result → Result → Option Bool
  | .win, .lose | .lose, .win | .tie, .tie => none
  | .win, _ | .tie, .win => some true
  | .lose, _ | .tie, .lose => some false

def finish (first second third : Result) : Bool :=
  match afterTwo first second with
  | some won => won
  | none => match third with
    | .win => true
    | .lose => false
    | .tie => first != .lose

theorem early_stop (f s last : Result) (winner : Bool) (h : afterTwo f s = some winner) :
    finish f s last = winner := by simp [finish,h]

/-- Winner conditions used by the solver. Equalities matter in all three. -/
theorem winFirst (a b x y : Nat) :
    finish .win (trick a b) (trick x y) = true ↔ ¬ (a < b ∧ x < y) := by
  unfold trick
  repeat' split
  all_goals simp [finish, afterTwo] <;> omega

theorem loseFirst (a b x y : Nat) :
    finish .lose (trick a b) (trick x y) = true ↔ b < a ∧ y < x := by
  unfold trick
  repeat' split
  all_goals simp [finish, afterTwo] <;> omega

theorem tieFirst (a b x y : Nat) :
    finish .tie (trick a b) (trick x y) = true ↔ b < a ∨ (a = b ∧ y ≤ x) := by
  unfold trick
  repeat' split
  all_goals simp [finish, afterTwo] <;> omega

end Truco
