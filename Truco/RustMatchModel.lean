import Truco.RustTransitionModel
import Truco.State

/-! Reviewed translation of `game_match.rs` match transition and query routines.
The hand state and caches use RustTransitionModel. Raw scores and card ids are
represented as natural numbers and strings. Import and JSON decoding are
separate operations. -/
namespace Truco.RustMatchModel

open Engine RustTransitionModel

structure State where
  nextDealer : Seat
  score : Scores
  current : Option (Hand × Caches)
  winner : Option Seat

def encode (x : Game) : State :=
  ⟨x.dealer,x.score,x.hand.map (fun h => (h,cached h)),RustExtracted.scoreWinner x.score⟩

-- Match::active_hand, followed by its legal/strategic query.
def query (x : State) (p : Seat) (onlyStrategic := false) : Except Error (List Action) :=
  match x.current with
  | none => .error .noHand
  | some (h, _) =>
    if onlyStrategic then RustTransitionModel.strategic h p else RustTransitionModel.legal h p

-- Match::sync_from_active_hand, using Rust's updated caches.
def sync (x : State) (h : Hand) (c : Caches) : State :=
  { x with
    score := h.score
    winner := c.matchWinner
    current := some (h,c)
    nextDealer := if c.handWinner.isSome then RustExtracted.otherPlayer h.dealer else x.nextDealer }

-- Match::apply_action: an error prevents all outer state writes.
def step (x : State) (p : Seat) (a : Action) : Except Error State :=
  match x.current with
  | none => .error .noHand
  | some (h,c) => match applyCached h c p a with
    | .error e => .error e
    | .ok (g,f) => .ok (sync x g f)

-- Match::current_player and the current-seat query/action entry points.
def currentPlayer (x : State) : Except Error Seat :=
  match x.current with
  | none => .error .noHand
  | some (_,c) => match c.next with
    | none => .error .handOver
    | some p => .ok p

def queryCurrent (x : State) (strategic := false) : Except Error (List Action) := do
  query x (← currentPlayer x) strategic

def stepCurrent (x : State) (a : Action) : Except Error (Seat × State) := do
  let p ← currentPlayer x
  return (p, ← step x p a)

end Truco.RustMatchModel
