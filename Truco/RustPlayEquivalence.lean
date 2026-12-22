import Truco.RustPlayExtracted
import Truco.RustTransitionEquivalence

namespace Truco.RustPlayEquivalence
open Engine RustTransitionEquivalence RustEquivalence

/-- The source's slice-index search and indexed removal return exactly the
same selected card and remaining ordered hand as the typed recursive removal. -/
theorem remove_eq (cards : List Held) (id : String) :
    RustPlayExtracted.remove cards id = RustTransitionModel.removeById cards id := by
  induction cards with
  | nil => rfl
  | cons c cs ih =>
    unfold RustPlayExtracted.remove at ih ⊢
    rw [List.findIdx?_cons]
    unfold RustTransitionModel.removeById
    by_cases e : c.id = id
    · simp [e, Bind.bind,Option.bind,Pure.pure]
    · simp only [beq_false_of_ne e,Bool.false_eq_true,↓reduceIte,if_neg e]
      cases f : cs.findIdx? (fun card => card.id == id) with
      | none => simp [f,Bind.bind,Option.bind] at ih ⊢; rw [← ih]; rfl
      | some i =>
        simp [f,Bind.bind,Option.bind] at ih ⊢
        rw [← ih]
        cases q : cs[i]? <;> rfl

theorem resolve_hand (h : Hand) (a b : Play) :
    (RustPlayExtracted.resolve h a b).hand = RustTransitionModel.resolveRound h a b := by
  unfold RustPlayExtracted.resolve RustTransitionModel.resolveRound
  dsimp only
  simp only [List.map_append,List.map_cons,List.map_nil]
  cases RustExtracted.winner (RustTransitionModel.originalLeader h)
    (h.rounds.map Round.winner ++ [RustExtracted.compare h.turnup.rank a b]) <;> rfl

/-- The extracted card-play routine agrees with the independently reviewed
state mutation on all projected states. -/
theorem play_model (h : Hand) (p : Seat) (id : String) (d : Bool) :
    (RustPlayExtracted.applyPlay h p id d).map RustPlayExtracted.Mutation.hand =
      RustTransitionModel.applyPlay h p id d := by
  unfold RustPlayExtracted.applyPlay RustTransitionModel.applyPlay
  rw [remove_eq]
  cases ph : h.phase <;> simp [RustPlayExtracted.isDecision,RustPlayExtracted.isPending,
    RustPlayExtracted.hidden,RustTransitionModel.hiddenAllowed,ph,Except.map]
  all_goals by_cases hide : d = true ∧ h.rounds = []
  all_goals try simp [hide,Except.map]
  all_goals cases rm : RustTransitionModel.removeById (h.hands p) id
  all_goals try simp [hide,rm,Except.map]
  all_goals rename_i pair
  all_goals rcases pair with ⟨c,rest⟩
  all_goals cases ld : h.lead <;> simp [hide,rm,ld,Except.map,resolve_hand]


/-- End-to-end card action theorem after the engine's active-turn check. -/
theorem play_step (h : Hand) (p : Seat) (id : String) (d : Bool) (v : Valid h)
    (act : h.actor = some p) :
    (RustPlayExtracted.applyPlay h p id d).map RustPlayExtracted.Mutation.hand = h.step p (.card id d) := by
  rw [play_model,← apply_action h p (.card id d) v]
  have ensured : RustTransitionModel.ensureActive h p = .ok () := by
    cases ph : h.phase <;> simp [RustTransitionModel.ensureActive,next_player,act,ph]
    simp [Hand.actor,ph] at act
  simp [RustTransitionModel.apply,ensured]


private theorem resolve_cache (h : Hand) (a b : Play) (ph : h.phase = .play) :
    let m := RustPlayExtracted.resolve h a b
    m.leader = m.hand.leader ∧ m.next = m.hand.actor ∧ m.matchWinner = champion m.hand.score := by
  unfold RustPlayExtracted.resolve
  dsimp only
  simp only [List.map_append,List.map_cons,List.map_nil]
  cases w : RustExtracted.winner (RustTransitionModel.originalLeader h)
      (h.rounds.map Round.winner ++ [RustExtracted.compare h.turnup.rank a b]) <;>
    simp [w,RustPlayExtracted.close,Hand.leader,Hand.actor,Hand.cardTurn,Round.next,
      List.getLast?_append,RustTransitionModel.ordinaryLeader,expected_leader,score_winner,ph]

/-- The generated cache writes are exactly those derived by the resulting
state. This includes the next ordinary leader, terminal nil next player and
score-derived match winner. -/
theorem play_cache (h : Hand) (p : Seat) (id : String) (d : Bool)
    (act : h.actor = some p) (m : RustPlayExtracted.Mutation)
    (ok : RustPlayExtracted.applyPlay h p id d = .ok m) :
    m.leader = m.hand.leader ∧ m.next = m.hand.actor ∧ m.matchWinner = champion m.hand.score := by
  unfold RustPlayExtracted.applyPlay at ok
  cases ph : h.phase with
  | done w => simp [Hand.actor,ph] at act
  | pending o => simp [RustPlayExtracted.isDecision,RustPlayExtracted.isPending,ph] at ok
  | decision q => simp [RustPlayExtracted.isDecision,RustPlayExtracted.isPending,ph] at ok
  | play =>
    simp only [RustPlayExtracted.isDecision,RustPlayExtracted.isPending,ph,Bool.false_eq_true,↓reduceIte] at ok
    split at ok
    · contradiction
    · cases r : RustPlayExtracted.remove (h.hands p) id with
      | none => simp [r] at ok
      | some pair =>
        rcases pair with ⟨card,rest⟩
        simp only [r] at ok
        cases ld : h.lead with
        | none =>
          simp [ld] at ok
          subst m
          simp [Hand.leader,Hand.actor,Hand.cardTurn,RustTransitionModel.ordinaryLeader,
            expected_leader,other_player,score_winner]
        | some a =>
          simp [ld] at ok
          subst m
          apply resolve_cache
          rfl

end Truco.RustPlayEquivalence
