import Truco.Resolution

namespace Truco.Engine
variable {x y : Game}

/-- A witness for the existence of a fresh legal deal. Nothing in the
transition semantics restricts deals to this particular choice. -/
private def sampleCards : Hands :=
  fun p => if p then [⟨"a",⟨0,0⟩⟩,⟨"b",⟨1,0⟩⟩,⟨"c",⟨2,0⟩⟩]
    else [⟨"d",⟨3,0⟩⟩,⟨"e",⟨4,0⟩⟩,⟨"f",⟨5,0⟩⟩]

theorem open_match (v : x.valid) (live : champion x.score = none) :
    ∃ y, Event x y := by
  cases act : x.actor with
  | none =>
    have low : ∀ p, x.score p < 12 := by
      unfold champion at live
      split at live
      · contradiction
      split at live
      · contradiction
      intro p
      cases p <;> omega
    have ok : Valid (deal x.dealer x.score ⟨6,0⟩ sampleCards) := by
      apply deal_valid low (by intro p; cases p <;> rfl)
      change (deal true (fun _ => 0) ⟨6,0⟩ sampleCards).distinct
      decide
    exact ⟨_,.start (start_iff.mpr ⟨live,act,rfl,ok⟩)⟩
  | some p =>
    cases x with
    | waiting => contradiction
    | seated h =>
      obtain ⟨_,g,_,ok⟩ := strategic_progress (show Valid h from v) (show h.actor = some p from act)
      exact ⟨.seated g,.act (game_step.mpr ⟨h,g,rfl,rfl,ok⟩)⟩

/-- A play sequence can be maximal only at a match winner. -/
theorem maximal_iff (v : x.valid) :
    (¬ ∃ y, Event x y) ↔ (champion x.score).isSome := by
  constructor
  · intro dead
    cases eq : champion x.score with
    | some => rfl
    | none => exact False.elim (dead (open_match v eq))
  · rintro won ⟨y,step⟩
    cases step with
    | start ok =>
      have := (start_iff.mp ok).1
      simp [this] at won
    | act ok => exact (terminal_match (t := ⟨0,0⟩) (cs := sampleCards) v won).2 ⟨y,ok⟩

/-- Every valid match can be played to completion within the proven budget. -/
theorem can_finish (v : x.valid) :
    ∃ y n, History x y n ∧ n ≤ x.fuel ∧ (champion y.score).isSome := by
  suffices ∀ b, x.fuel ≤ b → ∃ y n, History x y n ∧ n ≤ x.fuel ∧
      (champion y.score).isSome from this _ (Nat.le_refl _)
  intro b
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    intro bound
    cases e : champion x.score with
    | some => exact ⟨x,0,.nil _,Nat.zero_le _,by simp [e]⟩
    | none =>
      obtain ⟨y,step⟩ := open_match v e
      obtain ⟨valid,lt⟩ := match_progress v step
      obtain ⟨z,n,t,le,done⟩ := ih y.fuel (by omega) valid (Nat.le_refl _)
      exact ⟨z,n+1,.cons step t,by omega,done⟩

theorem load_valid {s : SavedGame} (ok : loadGame s = .ok x) :
    x.valid ∧ x.dealer = s.dealer ∧ x.score = s.score ∧ champion x.score = s.winner := by
  simp [loadGame,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · rename_i checks
    have win := checks.2
    cases q : s.current with
    | none =>
      simp [q,newGame,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
      split at ok
      · rename_i good
        cases ok
        exact ⟨good,rfl,rfl,win.symm⟩
      · contradiction
    | some e =>
      cases eq : restore e with
      | error => simp [q,eq] at ok
      | ok h =>
        simp [q,eq] at ok
        split at ok
        · rename_i test
          rcases test with ⟨⟨d,a⟩,b⟩
          cases ok
          have scores : (Game.seated h).score = s.score := by
            funext p
            cases p <;> assumption
          exact ⟨(restored.mp eq).2.1,d,scores,by rw [scores,win]⟩
        · contradiction
  · contradiction

end Truco.Engine
