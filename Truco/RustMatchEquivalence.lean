import Truco.RustMatchModel
import Truco.RustTransitionEquivalence
import Truco.Interface

namespace Truco.RustMatchEquivalence

open Engine RustTransitionModel RustTransitionEquivalence RustEquivalence

private theorem match_sync (h g : Hand) (p : Seat) (a : Action) (v : Valid h)
    (ok : h.step p a = .ok g) :
    RustMatchModel.sync (RustMatchModel.encode (.seated h)) g (cached g) =
      RustMatchModel.encode (.seated g) := by
  have vg := valid_step v ok
  have notDone : h.winner = none := by
    have act := (accepted ok).1
    cases ph : h.phase <;> simp [Hand.winner,Hand.actor,ph] at act ⊢
  have d := (conservation ok).2.2
  rw [cache_fields g vg]
  simp [RustMatchModel.sync,RustMatchModel.encode,Game.score,Game.dealer,Game.hand,notDone,
    score_winner,other_player,d,cache_fields g vg]

theorem match_step (x : Game) (p : Seat) (a : Action) (v : x.valid) :
    RustMatchModel.step (RustMatchModel.encode x) p a = (x.step p a).map RustMatchModel.encode := by
  cases x with
  | waiting d s => rfl
  | seated h =>
    have valid : Valid h := v
    change (match applyCached h (cached h) p a with
      | .error e => Except.error e
      | .ok (g,c) => Except.ok (RustMatchModel.sync (RustMatchModel.encode (Game.seated h)) g c)) = _
    rw [apply_cached h p a valid]
    cases e : h.step p a with
    | error err =>
      simp [Game.step,Game.hand,e,Bind.bind,Except.bind,Except.map]
    | ok g =>
      have sync := match_sync h g p a valid e
      simp only [Game.step,Game.hand,e,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map]
      exact congrArg Except.ok sync

theorem match_query (x : Game) (p : Seat) (b : Bool) (v : x.valid) :
    RustMatchModel.query (RustMatchModel.encode x) p b = x.query p b := by
  cases x with
  | waiting d s => rfl
  | seated h =>
    have valid : Valid h := v
    cases b <;> simp [RustMatchModel.query,RustMatchModel.encode,Game.hand,Game.query,
      legal_actions h p valid,strategic_actions h p valid]

theorem match_current (x : Game) (v : x.valid) :
    RustMatchModel.currentPlayer (RustMatchModel.encode x) = x.current := by
  cases x with
  | waiting d s => rfl
  | seated h =>
    simp [RustMatchModel.currentPlayer,RustMatchModel.encode,Game.hand,Game.current,cache_fields h v]
    cases h.actor <;> rfl

theorem match_query_current (x : Game) (b : Bool) (v : x.valid) :
    RustMatchModel.queryCurrent (RustMatchModel.encode x) b = x.queryCurrent b := by
  unfold RustMatchModel.queryCurrent Game.queryCurrent
  rw [match_current x v]
  cases x.current <;> simp [Bind.bind,Except.bind,match_query _ _ _ v]

theorem match_step_current (x : Game) (a : Action) (v : x.valid) :
    RustMatchModel.stepCurrent (RustMatchModel.encode x) a =
      (x.stepCurrent a).map (fun (p,y) => (p,RustMatchModel.encode y)) := by
  unfold RustMatchModel.stepCurrent Game.stepCurrent
  rw [match_current x v]
  cases x.current with
  | error e => rfl
  | ok p =>
    simp only [Bind.bind,Except.bind]
    rw [match_step x p a v]
    cases x.step p a <;> rfl

end Truco.RustMatchEquivalence
