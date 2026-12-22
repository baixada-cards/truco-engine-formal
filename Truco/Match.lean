import Truco.Rules

/-! Scoring, the raise ladder, and the boundary between hands.
A live score is below 12 by construction. true designates the first seat. -/
namespace Truco

inductive Stake where
  | one | three | six | nine | twelve
  deriving DecidableEq, Repr

def Stake.points : Stake → Nat
  | .one => 1 | .three => 3 | .six => 6 | .nine => 9 | .twelve => 12

def Stake.next : Stake → Option Stake
  | .one => some .three | .three => some .six | .six => some .nine
  | .nine => some .twelve | .twelve => none

theorem raises_increase (a b : Stake) (h : a.next = some b) :
    a.points < b.points := by
  cases a <;> cases b <;> first | contradiction | decide

structure Live where
  score : Bool → Fin 12
  dealer : Bool

inductive Transition where
  | over (winner : Bool)
  | continueWith (state : Live)

def award (s : Live) (w : Bool) (stake : Stake) : Transition :=
  let n := (s.score w).val + stake.points
  if h : n < 12 then
    .continueWith ⟨fun p => if p = w then ⟨n,h⟩ else s.score p, !s.dealer⟩
  else .over w

theorem award_rotates (s t : Live) (w : Bool) (k : Stake)
    (h : award s w k = .continueWith t) :
    t.dealer = !s.dealer ∧ t.score (!w) = s.score (!w) ∧
      (t.score w).val = (s.score w).val + k.points := by
  unfold award at h
  simp only at h
  split at h
  · cases h
    cases w <;> simp
  · contradiction

theorem clinch (s : Live) (w : Bool) (k : Stake) :
    award s w k = .over w ↔ 12 ≤ (s.score w).val + k.points := by
  simp [award]

inductive Opening where
  | ordinary | choose (seat : Bool) | automatic

def opening (s : Live) : Opening :=
  if (s.score true).val = 11 then
    if (s.score false).val = 11 then .automatic else .choose true
  else if (s.score false).val = 11 then .choose false else .ordinary

/-- Only the score and stake conditions. Turn legality is a separate concern. -/
def raiseTarget (s : Live) (k : Stake) : Option Stake :=
  match opening s with
  | .ordinary => k.next
  | _ => none

theorem no_raise_at_eleven (s : Live) (k : Stake) (p : Bool)
    (h : (s.score p).val = 11) : raiseTarget s k = none := by
  cases p <;> by_cases x : (s.score true).val = 11 <;>
    by_cases y : (s.score false).val = 11 <;> simp_all [raiseTarget, opening]

theorem accepted_eleven_wins_match (s : Live) (p : Bool)
    (h : (s.score p).val = 11) : award s p .three = .over p := by
  rw [clinch, h]
  decide

theorem accepted_eleven_loss (s : Live) (p : Bool) :
    award s (!p) .three = .over (!p) ↔ 9 ≤ (s.score (!p)).val := by
  rw [clinch]
  simp [Stake.points]

theorem fold_eleven_continues (s : Live) (p : Bool) (h : (s.score (!p)).val < 11) :
    ∃ t, award s (!p) .one = .continueWith t ∧ t.dealer = !s.dealer := by
  have h' : (s.score (!p)).val + Stake.one.points < 12 := by
    simp only [Stake.points]
    omega
  simp [award,h']

end Truco
