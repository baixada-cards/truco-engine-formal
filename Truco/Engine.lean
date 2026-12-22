import Truco.Match

/-! Deterministic two-seat engine. True is seat 0. The caller supplies the deal.
Turn, winner, and current leader are derived rather than mutable caches. -/
namespace Truco.Engine

abbrev Seat := Bool
abbrev Scores := Seat → Nat

structure Held where
  id : String
  face : Card
  deriving DecidableEq, Repr

abbrev Hands := Seat → List Held

def replace {α : Type} (f : Seat → α) (p : Seat) (x : α) : Seat → α :=
  fun q => if q = p then x else f q

def champion (s : Scores) : Option Seat :=
  if 12 ≤ s true then some true else if 12 ≤ s false then some false else none

def eleven (s : Scores) : Bool := s true == 11 || s false == 11

def chooser (s : Scores) : Option Seat :=
  if s true = 11 then (if s false = 11 then none else some true)
  else if s false = 11 then some false else none

structure Play where
  player : Seat
  card : Held
  down : Bool
  deriving DecidableEq, Repr

def comparePlays (turn : Rank) (a b : Play) : Option Seat :=
  match trick (visible a.down (level turn a.card.face)) (visible b.down (level turn b.card.face)) with
  | .win => some a.player
  | .lose => some b.player
  | .tie => none

structure Round where
  leader : Seat
  winner : Option Seat
  plays : List Play -- empty only for abbreviated imported history
  deriving DecidableEq, Repr

def Round.next (r : Round) : Seat := r.winner.getD r.leader

def perspective (first : Seat) : Option Seat → Result
  | none => .tie
  | some p => if p = first then .win else .lose

def side (first won : Seat) : Seat := if won then first else !first

def outcome (first : Seat) : List (Option Seat) → Option Seat
  | a :: b :: c :: _ => some (side first (finish (perspective first a) (perspective first b)
      (perspective first c)))
  | [a,b] => (afterTwo (perspective first a) (perspective first b)).map (side first)
  | _ => none

structure Offer where
  bySeat : Seat
  previous : Stake
  target : Stake
  deriving DecidableEq, Repr

inductive Phase where
  | play
  | decision (p : Seat)
  | pending (o : Offer)
  | done (winner : Seat)
  deriving DecidableEq, Repr

structure Hand where
  dealer : Seat
  score : Scores
  turnup : Card
  hands : Hands
  stake : Stake
  phase : Phase
  rounds : List Round := []
  lead : Option Play := none
  last : Option Seat := none

def deal (d : Seat) (s : Scores) (t : Card) (cards : Hands) : Hand :=
  { dealer := d, score := s, turnup := t, hands := cards
    stake := if s true = 11 ∧ s false = 11 then .three else .one
    phase := ((chooser s).map Phase.decision).getD .play }

def Hand.leader (h : Hand) : Seat :=
  (h.rounds.getLast?.map Round.next).getD (!h.dealer)

def Hand.verdict (h : Hand) : Option Seat := outcome (!h.dealer) (h.rounds.map Round.winner)

def Hand.cardTurn (h : Hand) : Seat :=
  match h.lead with
  | none => h.leader
  | some a => !a.player

def Hand.actor (h : Hand) : Option Seat :=
  match h.phase with
  | .decision p => some p
  | .pending o => some (!o.bySeat)
  | .play => some h.cardTurn
  | .done _ => none

def Hand.winner (h : Hand) : Option Seat :=
  match h.phase with
  | .done p => some p
  | _ => none

def Hand.close (h : Hand) (p : Seat) (k : Stake) : Hand :=
  { h with phase := .done p, score := replace h.score p (min 12 (h.score p + k.points)) }

def Hand.resolve (h : Hand) (a b : Play) : Hand :=
  let r : Round := ⟨h.leader, comparePlays h.turnup.rank a b, [a,b]⟩
  let g := { h with rounds := h.rounds ++ [r], lead := none }
  match g.verdict with
  | some w => g.close w h.stake
  | none => g

def Hand.put (h : Hand) (p : Seat) (c : Held) (down : Bool) : Hand :=
  let g := { h with hands := replace h.hands p ((h.hands p).erase c) }
  let b : Play := ⟨p,c,down⟩
  match h.lead with
  | none => { g with lead := some b }
  | some a => g.resolve a b

inductive Action where
  | card (id : String) (down : Bool)
  | raiseTo (n : Nat)
  | acceptRaise | fold | acceptEleven | foldEleven | concede
  deriving DecidableEq, Repr

inductive Error where
  | invalidState | handOver | noHand | inProgress | matchOver | outOfTurn
  | missingCard | hideFirst | cannotRaise | wrongTarget | noRaise | noDecision
  | raisePending | decisionPending | invalidPlayer
  deriving DecidableEq, Repr

/-- A legal choice binds each external action to its resolved private arguments. -/
inductive Effect where
  | put (c : Held) (down : Bool)
  | bid (previous target : Stake)
  | resume (k : Stake)
  | stop (w : Seat) (k : Stake)
  deriving DecidableEq, Repr

abbrev Choice := Action × Effect

def Hand.run (h : Hand) (p : Seat) : Effect → Hand
  | .put c down => h.put p c down
  | .bid k t => { h with last := some p, phase := .pending ⟨p,k,t⟩ }
  | .resume k => { h with phase := .play, stake := k }
  | .stop w k => h.close w k

def bids (h : Hand) (p : Seat) (k : Stake) : List Choice :=
  if eleven h.score || h.last == some p then [] else
    match k.next with
    | none => []
    | some t => [(.raiseTo t.points, .bid k t)]

def cardsFor (hidden : Bool) (c : Held) : List Choice :=
  [(.card c.id false, .put c false)] ++
    if hidden then [(.card c.id true, .put c true)] else []

def Hand.menu (h : Hand) (p : Seat) : List Choice :=
  match h.phase with
  | .done _ => []
  | .decision _ =>
    [(.acceptEleven, .resume .three), (.foldEleven, .stop (!p) .one),
     (.concede, .stop (!p) h.stake)]
  | .pending o =>
    [(.acceptRaise, .resume o.target), (.fold, .stop o.bySeat o.previous),
     (.concede, .stop (!p) o.previous)] ++ bids h p o.target
  | .play =>
    (h.hands p).flatMap (cardsFor (!h.rounds.isEmpty)) ++ bids h p h.stake ++
      [(.concede, .stop (!p) h.stake)]

def Hand.choices (h : Hand) (p : Seat) : List Choice :=
  if h.actor = some p then h.menu p else []

def Hand.legal (h : Hand) (p : Seat) : List Action := (h.choices p).map Prod.fst

def Hand.strategic (h : Hand) (p : Seat) := (h.legal p).filter (· != .concede)

def Hand.turnError (h : Hand) : Error := if h.actor.isNone then .handOver else .outOfTurn

def Hand.reject (h : Hand) (p : Seat) (a : Action) : Error :=
  if h.actor ≠ some p then h.turnError else
  match a with
  | .card _ down => match h.phase with
    | .decision _ => .decisionPending
    | .pending _ => .raisePending
    | _ => if down && h.rounds.isEmpty then .hideFirst else .missingCard
  | .raiseTo _ =>
    let available := match h.phase with
      | .pending o => bids h p o.target
      | .play => bids h p h.stake
      | _ => []
    if available.isEmpty then .cannotRaise else .wrongTarget
  | .acceptEleven | .foldEleven => .noDecision
  | .acceptRaise | .fold => .noRaise
  | .concede => .outOfTurn

def Hand.step (h : Hand) (p : Seat) (a : Action) : Except Error Hand :=
  match (h.choices p).lookup a with
  | some e => .ok (h.run p e)
  | none => .error (h.reject p a)

def Hand.query (h : Hand) (p : Seat) (onlyStrategic := false) : Except Error (List Action) :=
  if h.actor = some p then .ok (if onlyStrategic then h.strategic p else h.legal p)
  else .error h.turnError

end Truco.Engine
