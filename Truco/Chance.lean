import Truco.Boundary

namespace Truco.Engine.Chance

def deck : List Card :=
  (List.finRange 10).flatMap fun r => (List.finRange 4).map (Card.mk r)

set_option maxRecDepth 4096 in
theorem deck_unique : deck.Nodup := by decide

theorem deck_complete (c : Card) : c ∈ deck := by
  have all : ∀ r : Rank, ∀ s : Suit, Card.mk r s ∈ deck := by decide
  exact all c.rank c.suit

/-- Number of leaves of the ordered draw tree, without replacement. -/
def leaves (pool : List Card) : Nat → Nat
  | 0 => 1
  | n+1 => (pool.map fun c => leaves (pool.erase c) n).sum

def falling (m : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => m * falling (m-1) n

private theorem constant_sum (pool : List Card) (k : Nat) :
    (pool.map fun _ => k).sum = pool.length * k := by
  induction pool <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem leaf_count (pool : List Card) (n : Nat) :
    leaves pool n = falling pool.length n := by
  induction n generalizing pool with
  | zero => rfl
  | succ n ih =>
    rw [leaves,falling,← constant_sum]
    congr 1
    apply List.map_congr_left
    intro c hc
    rw [ih,List.length_erase_of_mem hc]

/-- Uniform draw at each node. A successful path has mass 1 / denominator. -/
def denominator (pool : List Card) : List Card → Option Nat
  | [] => some 1
  | c :: cs => if c ∈ pool then
      (denominator (pool.erase c) cs).map (pool.length * ·)
    else none

theorem path_mass (pool cs : List Card) (u : pool.Nodup) :
    denominator pool cs =
      if cs.Nodup ∧ cs ⊆ pool then some (falling pool.length cs.length) else none := by
  induction cs generalizing pool with
  | nil => simp [denominator,falling]
  | cons c cs ih =>
    by_cases hc : c ∈ pool
    · have rest : cs ⊆ pool.erase c ↔ c ∉ cs ∧ cs ⊆ pool := by
        constructor
        · intro h
          exact ⟨fun he => (u.mem_erase_iff.mp (h he)).1 rfl,
            fun _ he => (u.mem_erase_iff.mp (h he)).2⟩
        · rintro ⟨hn,hs⟩ a ha
          exact u.mem_erase_iff.mpr ⟨fun e => hn (e ▸ ha),hs ha⟩
      simp [denominator,hc,ih _ (u.erase c),rest,List.length_erase_of_mem hc,
        List.cons_subset,falling,and_assoc,and_left_comm,and_comm,apply_ite Option.map]
    · simp [denominator,hc,List.cons_subset]

theorem seven_draws (cs : List Card) (size : cs.length = 7) :
    leaves deck 7 = 93963542400 ∧
    denominator deck cs = if cs.Nodup then some 93963542400 else none := by
  rw [leaf_count,path_mass _ _ deck_unique,size]
  have sub : cs ⊆ deck := fun c _ => deck_complete c
  simp only [sub,and_true]
  exact ⟨rfl,rfl⟩

/-- Turnup, then the ordered cards of seat 0 and seat 1. With unique
identifiers, support coincides with successful creation of a fresh hand. -/
theorem deal_support (d : Seat) (s : Scores) (t : Card) (cs : Hands)
    (live : ∀ p, s p < 12) (sizes : ∀ p, (cs p).length = 3)
    (ids : ((cs true ++ cs false).map Held.id).Nodup) :
    denominator deck (t :: (cs true ++ cs false).map Held.face) = some 93963542400 ↔
      newHand d s t cs = .ok (deal d s t cs) := by
  rw [(seven_draws _ (by simp [sizes])).2,fresh_iff]
  have inv : (deal d s t cs).inventory = cs true ++ cs false := by
    simp [Hand.inventory,Hand.plays,deal]
  constructor
  · intro h
    refine ⟨rfl, deal_valid live sizes ?_⟩
    unfold Hand.distinct
    rw [inv]
    split at h
    · exact ⟨ids,by assumption⟩
    · contradiction
  · rintro ⟨_,v⟩
    have u := v.unique.2
    rw [inv] at u
    exact if_pos u

end Truco.Engine.Chance
