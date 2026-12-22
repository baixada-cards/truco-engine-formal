import Truco.State

/-! Boundary operations for numeric player ids and calls that select the
current player implicitly. Rejected commands return no replacement state. -/
namespace Truco.Engine

def Game.current (g : Game) : Except Error Seat :=
  match g.hand with
  | none => .error .noHand
  | some h => match h.actor with
    | none => .error .handOver
    | some p => .ok p

def Game.queryCurrent (g : Game) (strategic := false) : Except Error (List Action) := do
  g.query (← g.current) strategic

def Game.stepCurrent (g : Game) (a : Action) : Except Error (Seat × Game) := do
  let p ← g.current
  return (p, ← g.step p a)

def Game.stepFor (g : Game) (id : Nat) (a : Action) : Except Error Game :=
  match id with
  | 0 => g.step true a
  | 1 => g.step false a
  | _ => match g.hand with
    | some h => .error h.turnError
    | none => .error .noHand

def Game.playerViewFor (g : Game) (id : Nat) :=
  match id with
  | 0 => Except.ok (g.playerView true)
  | 1 => .ok (g.playerView false)
  | _ => .error Error.invalidPlayer

theorem current_action {g next : Game} {a : Action} {p : Seat} :
    g.stepCurrent a = .ok (p,next) ↔ g.actor = some p ∧ g.step p a = .ok next := by
  cases g with
  | waiting => simp [Game.stepCurrent,Game.current,Game.hand,Game.actor,Bind.bind,Except.bind]
  | seated h =>
    cases e : h.actor with
    | none =>
      simp [Game.stepCurrent,Game.current,Game.hand,Game.actor,e,
        Bind.bind,Except.bind]
    | some q =>
      simp [Game.stepCurrent,Game.current,Game.hand,Game.actor,e,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
      cases f : Game.step (.seated h) q a <;> by_cases eq : q = p <;> simp_all

end Truco.Engine
