import Truco.Validity

namespace Truco.Engine

/-- The compact ordinary award check is equivalent to an actual possible
previous winner score. This also distinguishes a one-point award at eleven
from an ordinary one-point award. -/
theorem ordinaryAward_iff (h : Hand) (w : Seat) (k : Stake) (bound : h.score w ≤ 12) :
    h.ordinaryAward w k = true ↔ h.score (!w) < 11 ∧
      ∃ prior, prior < 11 ∧ min 12 (prior + k.points) = h.score w := by
  simp only [Hand.ordinaryAward,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true_iff,
    bne_iff_ne]
  constructor
  · rintro ⟨⟨loser,award⟩,ordinary⟩
    refine ⟨loser,h.score w - k.points,?_,?_⟩
    · cases k <;> simp_all [Stake.points] <;> omega
    · omega
  · rintro ⟨loser,prior,low,award⟩
    have kp := stake_bound k
    refine ⟨⟨loser,?_⟩,?_⟩
    · omega
    · cases k <;> simp_all [Stake.points] <;> omega

/-- A three-point special award determines an existential initial score
with at least one player at eleven before any cards were played. -/
theorem elevenAward_iff (s : Scores) (w : Seat) (bound : s w ≤ 12) :
    (3 ≤ s w ∧ (s (!w) = 11 ∨ s w = 12)) ↔
      ∃ prior, prior < 12 ∧ (s (!w) = 11 ∨ prior = 11) ∧
        min 12 (prior + 3) = s w := by
  constructor
  · rintro ⟨award,loser|winner⟩
    · exact ⟨s w - 3,by omega,Or.inl loser,by omega⟩
    · exact ⟨11,by omega,Or.inr rfl,by omega⟩
  · rintro ⟨prior,low,loser|winner,award⟩ <;> omega

/-- Folding at the eleven decision awards one to a player who started
strictly below eleven. The loser was the sole player at eleven. -/
theorem elevenFoldAward_iff (s : Scores) (w : Seat) :
    (1 ≤ s w ∧ s (!w) = 11 ∧ s w ≤ 11) ↔
      ∃ prior, prior < 11 ∧ s (!w) = 11 ∧ min 12 (prior + 1) = s w := by
  constructor
  · rintro ⟨award,loser,bound⟩
    exact ⟨s w - 1,by omega,loser,by omega⟩
  · rintro ⟨prior,bound,loser,award⟩
    exact ⟨by omega,loser,by omega⟩

/-- Every accepted finished hand admits a legal prior-score and award witness.
The last disjunction identifies the three distinct scoring regimes. -/
theorem finishedAwardWitness {h : Hand} {w : Seat} (valid : Valid h)
    (win : h.winner = some w) :
    ∃ (prior : Nat) (k : Stake), prior < 12 ∧ h.score (!w) < 12 ∧
      h.stake.points ≤ k.points ∧ min 12 (prior + k.points) = h.score w ∧
      ((prior < 11 ∧ h.score (!w) < 11) ∨
        (k = .three ∧ (prior = 11 ∨ h.score (!w) = 11)) ∨
        (k = .one ∧ prior < 11 ∧ h.score (!w) = 11)) := by
  have t := valid.status.result
  rw [win] at t
  have bound := valid.status.bound w
  have hist := (Bool.and_eq_true_iff.mp t).2
  have low : h.score (!w) < 12 := by
    simp only [Hand.finishedTerms,Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.1.1.1.1.2
  simp only [Hand.finishedHistory,Bool.or_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at hist
  rcases hist with ((direct|fold)|special)|elevenFold
  · obtain ⟨loser,prior,pre,award⟩ := (ordinaryAward_iff h w h.stake bound).mp direct.2
    exact ⟨prior,h.stake,by omega,low,Nat.le_refl _,award,Or.inl ⟨pre,loser⟩⟩
  · obtain ⟨k,_,fold⟩ := List.any_eq_true.mp fold.2
    simp only [Hand.terminalFold,Bool.and_eq_true,decide_eq_true_eq] at fold
    obtain ⟨loser,prior,pre,award⟩ := (ordinaryAward_iff h w k bound).mp fold.2
    exact ⟨prior,k,by omega,low,fold.1.1.1.1.1,award,Or.inl ⟨pre,loser⟩⟩
  · have points := special.1.2
    obtain ⟨prior,pre,eleven,award⟩ := (elevenAward_iff h.score w bound).mp ⟨points,special.2⟩
    refine ⟨prior,.three,pre,low,?_,award,Or.inr (Or.inl ⟨rfl,eleven.symm⟩)⟩
    rw [special.1.1.1.2]
    exact Nat.le_refl _
  · have points := (stake_bound h.stake).1
    have awardBound : h.stake.points ≤ h.score w := by
      simp only [Hand.finishedTerms,Bool.and_eq_true,decide_eq_true_eq] at t
      exact t.1.1.1.1.1
    obtain ⟨prior,pre,loser,award⟩ := (elevenFoldAward_iff h.score w).mp
      ⟨by omega,elevenFold.1.2,elevenFold.2⟩
    refine ⟨prior,.one,by omega,low,?_,award,Or.inr (Or.inr ⟨rfl,pre,loser⟩)⟩
    rw [elevenFold.1.1.1]
    exact Nat.le_refl _

end Truco.Engine
