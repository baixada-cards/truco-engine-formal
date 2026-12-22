import Truco.Transitions

namespace Truco.Engine
variable {h g : Hand} {p : Seat} {a : Action}

theorem put_fields (h : Hand) (p : Seat) (c : Held) (d : Bool) :
    (h.put p c d).hands = replace h.hands p ((h.hands p).erase c) ∧
    (h.put p c d).plays = h.plays ++ [⟨p,c,d⟩] ∧
    (h.put p c d).turnup = h.turnup ∧ (h.put p c d).dealer = h.dealer ∧
    (h.put p c d).rounds.length = h.rounds.length + h.lead.toList.length ∧
    (h.put p c d).lead = (if h.lead.isSome then none else some ⟨p,c,d⟩) := by
  cases e : h.lead with
  | none => simp [Hand.put,e,Hand.plays]
  | some b =>
    unfold Hand.put Hand.resolve
    simp only [e]
    split <;> simp [Hand.close,Hand.plays,e]

theorem conservation (ok : h.step p a = .ok g) :
    h.inventory.Perm g.inventory ∧ g.turnup = h.turnup ∧ g.dealer = h.dealer := by
  cases implements ok with
  | put c d _ _ held _ =>
    obtain ⟨hands,plays,turn,dealer,_⟩ := put_fields h p c d
    refine ⟨?_,turn,dealer⟩
    unfold Hand.inventory
    rw [hands,plays,List.map_append,← List.append_assoc]
    apply List.Perm.trans _ (List.perm_append_singleton c _).symm
    have per := List.perm_cons_erase held
    cases p
    · simp [replace,← List.append_assoc]
      exact ((per.append_left (h.hands true)).append_right _).trans
        (List.perm_middle.append_right _)
    · simp [replace,← List.append_assoc]
      exact (per.append_right _).append_right _
  | _ => exact ⟨List.Perm.refl _,rfl,rfl⟩

theorem distinct_preserved (ok : h.step p a = .ok g) (u : h.distinct) : g.distinct := by
  obtain ⟨per,t,_⟩ := conservation ok
  unfold Hand.distinct
  rw [t]
  exact ⟨(per.map Held.id).nodup_iff.mp u.1,
    ((per.map Held.face).cons _).nodup_iff.mp u.2⟩

theorem counts_preserved (ok : h.step p a = .ok g) (q : Seat) :
    g.count q = h.count q := by
  cases implements ok with
  | put c d _ turn held _ =>
    obtain ⟨hands,_,_,_,rounds,lead⟩ := put_fields h p c d
    have pos := List.length_pos_of_mem held
    have len := List.length_erase_of_mem held
    unfold Hand.count
    rw [hands,rounds,lead]
    cases e : h.lead with
    | none =>
      by_cases eq : q = p
      · subst q; simp [replace,len]; omega
      · simp [replace,eq,Ne.symm eq]
    | some b =>
      simp only [Hand.cardTurn,e] at turn
      subst p
      cases q <;> cases eb : b.player <;> simp [replace,eb] at * <;> omega
  | _ => rfl

theorem score_after (ok : h.step p a = .ok g) :
    (g.winner = none ∧ g.score = h.score) ∨
      ∃ w k, g.winner = some w ∧ g.score (!w) = h.score (!w) ∧
        g.score w = min 12 (h.score w + Stake.points k) := by
  have close : ∀ (z : Hand) (w : Seat) (k : Stake), z.score = h.score →
      (z.close w k).winner = some w ∧ (z.close w k).score (!w) = h.score (!w) ∧
      (z.close w k).score w = min 12 (h.score w + k.points) := by
    intro z w k eq
    cases w <;> simp [Hand.close,Hand.winner,eq,replace]
  cases implements ok with
  | stop w k _ _ => exact .inr ⟨w,k,close h w k rfl⟩
  | put c d ph _ _ _ =>
    unfold Hand.put
    split
    · exact .inl ⟨by simp [Hand.winner,ph],rfl⟩
    · unfold Hand.resolve
      dsimp only
      split
      · rename_i w _
        exact .inr ⟨w,h.stake,close _ w _ rfl⟩
      · exact .inl ⟨by simp [Hand.winner,ph],rfl⟩
  | _ => exact .inl ⟨rfl,rfl⟩

theorem scored_winner (w : Seat) (k : Stake) (live : h.score (!w) < 12) :
    champion (h.close w k).score =
      if 12 ≤ h.score w + k.points then some w else none := by
  cases w <;> simp [Hand.close,champion,replace] at * <;> simp [Nat.not_le.mpr live,Nat.le_min]

def Hand.remaining (h : Hand) := (h.hands true).length + (h.hands false).length

/-- Remaining cards dominate bidding. A pending offer consumes an extra
unit relative to its acceptance. Values are positive until terminal. -/
def Hand.fuel (h : Hand) : Nat :=
  match h.phase with
  | .done _ => 0
  | .decision _ => h.remaining * 30 + 29
  | .pending o => h.remaining * 30 + (26 - 2 * o.target.points) + 1
  | .play => h.remaining * 30 + (26 - 2 * h.stake.points)

theorem stake_bound (k : Stake) : 1 ≤ k.points ∧ k.points ≤ 12 := by cases k <;> decide

theorem fuel_bounds (h : Hand) : h.fuel ≤ h.remaining * 30 + 29 ∧
    (h.actor.isSome → h.remaining * 30 < h.fuel) := by
  unfold Hand.fuel Hand.actor
  cases h.phase with
  | done => simp
  | decision => simp
  | pending o => have := stake_bound o.target; simp <;> omega
  | play => have := stake_bound h.stake; simp <;> omega

theorem decreases (ok : h.step p a = .ok g) : g.fuel < h.fuel := by
  have lt := (fuel_bounds h).2 (by simp [(accepted ok).1])
  have le := (fuel_bounds g).1
  cases implements ok with
  | stop => exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt
  | put c d _ _ held _ =>
    have less : (h.put p c d).remaining < h.remaining := by
      unfold Hand.remaining
      rw [(put_fields h p c d).1]
      have := List.length_pos_of_mem held
      cases p <;> simp [replace,List.length_erase_of_mem held] <;> omega
    omega
  | raise k t base _ _ ladder =>
    have := raises_increase k t ladder
    have := stake_bound t
    rcases base with ⟨ph,rfl⟩ | ⟨o,ph,rfl⟩ <;>
      simp only [Hand.fuel,Hand.run,Hand.remaining,ph] <;> omega
  | accept o ph => simp [Hand.fuel,Hand.run,Hand.remaining,ph]
  | choose ph => simp [Hand.fuel,Hand.run,Hand.remaining,ph,Stake.points]

inductive Trace : Hand → Hand → Nat → Prop where
  | nil (h) : Trace h h 0
  | cons {h g z p a n} : h.step p a = .ok g → Trace g z n → Trace h z (n+1)

theorem trace_bound {n : Nat} (t : Trace h g n) : n + g.fuel ≤ h.fuel := by
  induction t with
  | nil => simp
  | cons ok _ ih => have := decreases ok; omega

theorem trace_inventory {n : Nat} (t : Trace h g n) :
    h.inventory.Perm g.inventory ∧ ∀ q, g.count q = h.count q := by
  induction t with
  | nil => exact ⟨List.Perm.refl _,fun _ => rfl⟩
  | cons ok _ ih => exact ⟨(conservation ok).1.trans ih.1,
      fun q => (ih.2 q).trans (counts_preserved ok q)⟩

end Truco.Engine
