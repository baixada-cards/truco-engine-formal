import Truco.RustMatchEquivalence
import Truco.RustImport

namespace Truco.RustMatchModel
open Engine RustMatchEquivalence RustTransitionModel

/-- Expose the cache fields which the match import proof projects away. -/
def withCaches (x : RustMatch.State) : State :=
  ⟨x.dealer,x.score,x.hand.map (fun h => (h,cached h)),x.winner⟩

def project (x : State) : RustMatch.State :=
  ⟨x.nextDealer,x.score,x.winner,x.current.map Prod.fst⟩

theorem encode_project (x : Game) : project (encode x) = RustMatch.encode x := by
  simp [project,encode,RustMatch.encode,RustEquivalence.score_winner,Option.map_map,Function.comp_def]

theorem encode_caches (x : Game) : withCaches (RustMatch.encode x) = encode x := by
  simp [withCaches,encode,RustMatch.encode,RustEquivalence.score_winner]

/-- Numeric IDs outside the two seats cannot match the active player.
A decided hand takes precedence over an out-of-turn error. -/
def stepFor (x : State) (id : Nat) (a : Action) : Except Error State :=
  match id with
  | 0 => step x true a
  | 1 => step x false a
  | _ => match x.current with
    | none => .error .noHand
    | some (_,c) => if c.handWinner.isSome then .error .handOver else .error .outOfTurn

theorem numeric_action (x : Game) (id : Nat) (a : Action) (v : x.valid) :
    stepFor (encode x) id a = (x.stepFor id a).map encode := by
  match id with
  | 0 => exact match_step x true a v
  | 1 => exact match_step x false a v
  | _+2 =>
    cases x with
    | waiting => rfl
    | seated h =>
      cases ph : h.phase <;>
        simp [stepFor,encode,Game.stepFor,Game.hand,cached,ph,Hand.turnError,Hand.actor,Except.map]

def execute (x : State) : Command → Except Error State
  | .start t cs => (RustMatch.start (project x) t cs).map withCaches
  | .act p a => step x p a

def executeAll (x : State) : List Command → Except Error State
  | [] => .ok x
  | c :: cs => (execute x c).bind fun y => executeAll y cs

theorem execute_all (x : Game) (cs : List Command) (v : x.valid) :
    executeAll (encode x) cs = (Engine.replay x cs).map encode := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have eq : execute (encode x) c = (Command.run x c).map encode := by
      cases c with
      | act => exact match_step _ _ _ v
      | start t hands =>
        simp only [execute,Command.run,encode_project,RustMatch.start_hand]
        cases x.start t hands <;> simp [Except.map,encode_caches]
    rw [executeAll,Engine.replay,eq]
    cases ok : Command.run x c with
    | error => rfl
    | ok y =>
      have event : Event x y := by
        cases c with
        | start => exact .start ok
        | act => exact .act ok
      exact ih y (match_progress v event).1

/-- Includes every cached field after every successful prefix and the
first error if the import or a subsequent command fails. -/
theorem import_and_execute (s : SavedGame) (cs : List Command) :
    (RustMatch.load s).bind (fun x => executeAll (withCaches x) cs) =
      ((loadGame s).bind (fun g => Engine.replay g cs)).map encode := by
  rw [RustMatch.load_eq]
  cases e : loadGame s with
  | error => rfl
  | ok g =>
    simp only [Except.map,Except.bind,encode_caches]
    exact execute_all g cs (load_valid e).1

end Truco.RustMatchModel
