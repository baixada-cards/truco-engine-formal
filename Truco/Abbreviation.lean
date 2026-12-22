import Truco.Observation

namespace Truco.Engine

private theorem cover (xs ys : List Rank) (u : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp u
    have mem := sub (List.mem_cons_self ..)
    have bound := ih (ys.erase x) tail (by
      intro z hz
      have ne : z ≠ x := fun eq => absent (eq ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hz)))
    rw [List.length_erase_of_mem mem] at bound
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

private theorem unused (blocked : List Rank) (bound : blocked.length < 10) :
    ∃ r, r ∉ blocked := by
  apply Classical.byContradiction
  intro contra
  have sub : List.finRange 10 ⊆ blocked := by
    intro r _
    exact Classical.byContradiction fun h => contra ⟨r,h⟩
  have len := cover _ _ (by decide : (List.finRange 10).Nodup) sub
  exact Nat.not_le.mpr bound len

/-- With a missing pair, at most five other physical faces (turnup included)
can be committed. Two free ordinary ranks suffice for every round result. -/
theorem complete_pair (t : Rank) (used : List Card) (limit : used.length ≤ 5)
    (lead : Seat) (winner : Option Seat) (i j : String) :
    ∃ a b : Card, a ∉ used ∧ b ∉ used ∧ a ≠ b ∧
      comparePlays t ⟨lead,⟨i,a⟩,false⟩ ⟨!lead,⟨j,b⟩,false⟩ = winner := by
  obtain ⟨x,hx⟩ := unused (wild t :: used.map Card.rank) (by simp; omega)
  obtain ⟨y,hy⟩ := unused (x :: wild t :: used.map Card.rank) (by simp; omega)
  simp only [List.mem_cons,not_or] at hx hy
  have free (r : Rank) (h : r ∉ used.map Card.rank) (s : Suit) :
      Card.mk r s ∉ used := fun mem => h (List.mem_map_of_mem mem)
  cases winner with
  | none =>
    refine ⟨⟨x,0⟩,⟨x,1⟩,free _ hx.2 _,free _ hx.2 _,by simp,?_⟩
    simp [comparePlays,visible,level,hx.1,trick]
  | some w =>
    have pair : ∃ a b : Card, a ∉ used ∧ b ∉ used ∧ level t a < level t b := by
      have ne : y.val ≠ x.val := fun h => hy.1 (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact ⟨⟨y,0⟩,⟨x,0⟩,free _ hy.2.2 _,free _ hx.2 _,
          (plain_order _ _ _ hy.2.1 hx.1).mpr lt⟩
      · exact ⟨⟨x,0⟩,⟨y,0⟩,free _ hx.2 _,free _ hy.2.2 _,
          (plain_order _ _ _ hx.1 hy.2.1).mpr gt⟩
    obtain ⟨a,b,fa,fb,lt⟩ := pair
    have ne : a ≠ b := fun e => Nat.lt_irrefl _ (e ▸ lt : level t b < level t b)
    by_cases eq : lead = w
    · exact ⟨b,a,fb,fa,Ne.symm ne,by simp [comparePlays,visible,trick,lt,eq]⟩
    · have opp : (!lead) = w := by cases lead <;> cases w <;> simp_all
      exact ⟨a,b,fa,fb,ne,by simp [comparePlays,visible,trick,lt,Nat.not_lt.mpr (Nat.le_of_lt lt),opp]⟩

/-- Fill missing rounds jointly. IDs are supplied by the caller, so this
relation only claims physical-face freshness and the recorded results. -/
inductive PairCompletion (t : Rank) : List Card → List (Seat × Option Seat × String × String) → Prop
  | nil (used) : PairCompletion t used []
  | cons {used rest p w i j a b} :
      a ∉ used → b ∉ used → a ≠ b →
      comparePlays t ⟨p,⟨i,a⟩,false⟩ ⟨!p,⟨j,b⟩,false⟩ = w →
      PairCompletion t (a :: b :: used) rest →
      PairCompletion t used ((p,w,i,j) :: rest)

theorem complete_summaries (t : Rank) (used : List Card)
    (missing : List (Seat × Option Seat × String × String))
    (fits : used.length + 2 * missing.length ≤ 7) :
    PairCompletion t used missing := by
  induction missing generalizing used with
  | nil => exact .nil _
  | cons x rest ih =>
    obtain ⟨p,w,i,j⟩ := x
    simp only [List.length_cons] at fits
    obtain ⟨a,b,ha,hb,ne,result⟩ := complete_pair t used (by omega) p w i j
    exact .cons ha hb ne result (ih _ (by simp only [List.length_cons]; omega))

end Truco.Engine
