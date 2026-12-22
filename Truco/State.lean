import Truco.Engine

namespace Truco.Engine

def Hand.plays (h : Hand) : List Play := h.rounds.flatMap Round.plays ++ h.lead.toList

def Hand.inventory (h : Hand) : List Held :=
  h.hands true ++ h.hands false ++ h.plays.map Play.card

def Hand.distinct (h : Hand) : Prop :=
  (h.inventory.map Held.id).Nodup ∧ (h.turnup :: h.inventory.map Held.face).Nodup

instance (h : Hand) : Decidable h.distinct := by unfold Hand.distinct; infer_instance

def Hand.count (h : Hand) (p : Seat) : Nat :=
  (h.hands p).length + h.rounds.length + (if h.lead.map Play.player = some p then 1 else 0)

def consistent (turn : Rank) (leader : Seat) : List Round → Bool
  | [] => true
  | r :: rs =>
    r.leader == leader && (match r.plays with
    | [] => true
    | [a,b] => a.player == leader && b.player == !leader && comparePlays turn a b == r.winner
    | _ => false) && consistent turn r.next rs

def Hand.shape (h : Hand) : Bool :=
  let first := match h.rounds with
    | [] => h.lead.toList
    | r :: _ => r.plays
  h.score true ≤ 12 && h.score false ≤ 12 && h.rounds.length ≤ 3 &&
    consistent h.turnup.rank (!h.dealer) h.rounds && h.lead.all (·.player == h.leader) &&
    first.all (!·.down) && decide h.distinct && h.count true == 3 && h.count false == 3

/-- Number of steps along the raise ladder from the starting stake. -/
def stakeIndex : Stake → Nat
  | .one => 0 | .three => 1 | .six => 2 | .nine => 3 | .twelve => 4

/-- Pending responses alternate seats from the player entitled to play the next card. -/
def pendingSeat (actor : Seat) (base previous : Stake) : Seat :=
  if (stakeIndex previous - stakeIndex base) % 2 = 0 then actor else !actor

def Hand.unplayed (h : Hand) : Bool := h.rounds.isEmpty && h.lead.isNone

def openingLast (actor : Seat) (stake : Stake) : Option Seat :=
  if stake == .one then none
  else some (if stakeIndex stake % 2 = 1 then actor else !actor)

def Hand.openingBidAllowed (h : Hand) : Bool :=
  !h.unplayed || stakeIndex h.stake % 2 == 0

def Hand.openingAccepted (h : Hand) : Bool :=
  !h.unplayed || h.last == openingLast h.cardTurn h.stake

def Hand.liveTerms (h : Hand) : Bool :=
  let special := eleven h.score
  match h.phase with
  | .decision p =>
    chooser h.score == some p && h.stake == .one && h.last.isNone &&
      h.rounds.isEmpty && h.lead.isNone
  | .pending o =>
    !special && h.stake.points ≤ o.previous.points && o.previous.next == some o.target &&
      h.last == some o.bySeat && o.bySeat == pendingSeat h.cardTurn h.stake o.previous && h.openingBidAllowed
  | .play =>
    if special then h.stake == .three && h.last.isNone
    else if h.stake == .one then h.last.isNone else h.last.isSome && h.openingAccepted
  | .done _ => false

/-- In an ordinary hand the previous scores of both players were below eleven.
A one-point award can therefore never finish a match. -/
def Hand.ordinaryAward (h : Hand) (w : Seat) (k : Stake) : Bool :=
  h.score (!w) < 11 && k.points ≤ h.score w && (k != .one || h.score w < 12)

def Hand.terminalAccepted (h : Hand) : Bool :=
  h.stake == .one || (h.last.isSome && h.openingAccepted)

def Hand.terminalFold (h : Hand) (w : Seat) (k : Stake) : Bool :=
  h.stake.points ≤ k.points && k.next.isSome && w == pendingSeat h.cardTurn h.stake k &&
    h.openingBidAllowed && (h.stake == .one || h.last == some w) && h.ordinaryAward w k

def Hand.terminalDirect (h : Hand) (w : Seat) : Bool :=
  h.verdict.isSome || w == !h.cardTurn

/-- The deleted award and final negotiation can be reconstructed up to
existence from a terminal snapshot. A fold during a re-raise may pay more
than the stored accepted stake. -/
def Hand.finishedHistory (h : Hand) (w : Seat) : Bool :=
  (h.terminalDirect w && h.terminalAccepted && h.ordinaryAward w h.stake) ||
  (h.verdict.isNone && ([.one,.three,.six,.nine] : List Stake).any (h.terminalFold w)) ||
  (h.terminalDirect w && h.stake == .three && h.last.isNone &&
    3 ≤ h.score w && (h.score (!w) == 11 || h.score w == 12)) ||
  (h.stake == .one && h.unplayed && h.score (!w) == 11 && h.score w ≤ 11)

/-- A finished hand must reflect a positive award of at least its accepted stake.
A decided trick sequence can have neither a later completed round nor an outstanding lead. -/
def Hand.finishedTerms (h : Hand) (w : Seat) : Bool :=
  h.stake.points ≤ h.score w && h.score (!w) < 12 &&
    h.verdict.all (· == w) && (h.verdict.isNone || h.lead.isNone) &&
    (outcome (!h.dealer) ((h.rounds.dropLast).map Round.winner)).isNone && h.finishedHistory w

/-- Mirror the import contract. Finished exports may also be folds or concessions. -/
def Hand.validate (h : Hand) (nextPlayer : Option Seat) : Except Error Unit := do
  unless h.shape do throw .invalidState
  match h.phase with
  | .done w =>
    unless nextPlayer.isNone && h.finishedTerms w do throw .invalidState
  | _ =>
    unless (champion h.score).isNone && h.liveTerms do throw .invalidState
    unless (outcome (!h.dealer) (h.rounds.dropLast.map Round.winner)).isNone do throw .invalidState
    if h.verdict.isSome then throw .handOver
    unless nextPlayer == h.actor do throw .invalidState

/-- Some input snapshots retain the current lead in the player's hand. -/
def Hand.normalize (h : Hand) : Hand :=
  let last := match h.phase with
    | .pending o => h.last.or (some o.bySeat)
    | _ => if h.stake == .one then none else h.last
  let hands := match h.lead with
    | none => h.hands
    | some a => replace h.hands a.player ((h.hands a.player).eraseP (·.id == a.card.id))
  { h with last, hands }

structure Export where
  hand : Hand
  leader : Seat
  nextPlayer : Option Seat
  matchWinner : Option Seat

def Hand.save (h : Hand) : Export := ⟨h, h.leader, h.actor, champion h.score⟩

/-- The optional retained lead must name the same physical card in the hand. -/
def Hand.leadConsistent (h : Hand) : Bool :=
  h.lead.all fun a => (h.hands a.player).all fun c => c.id != a.card.id || decide (c.face = a.card.face)

def restore (x : Export) : Except Error Hand := do
  unless x.hand.leadConsistent do throw .invalidState
  let h := x.hand.normalize
  unless x.leader == h.leader do throw .invalidState
  h.validate x.nextPlayer
  unless x.matchWinner == champion h.score do throw .invalidState
  return h

def newHand (d : Seat) (s : Scores) (t : Card) (cards : Hands) : Except Error Hand := do
  let h := deal d s t cards
  h.validate h.actor
  return h

/-- A match has a single source of truth for the score and dealer. -/
inductive Game where
  | waiting (dealer : Seat) (score : Scores)
  | seated (hand : Hand)

def validScores (s : Scores) : Bool :=
  s true ≤ 12 && s false ≤ 12 && !(s true == 12 && s false == 12)

def newGame (d : Seat) (s : Scores) : Except Error Game := do
  unless validScores s do throw .invalidState
  return .waiting d s

def Game.hand : Game → Option Hand
  | .waiting .. => none
  | .seated h => some h

def Game.score : Game → Scores
  | .waiting _ s => s
  | .seated h => h.score

def Game.dealer : Game → Seat
  | .waiting d _ => d
  | .seated h => if h.winner.isSome then !h.dealer else h.dealer

def Game.actor (g : Game) := g.hand.bind Hand.actor

def Game.start (g : Game) (t : Card) (cards : Hands) : Except Error Game := do
  if (champion g.score).isSome then throw .matchOver
  if g.actor.isSome then throw .inProgress
  return .seated (← newHand g.dealer g.score t cards)

def Game.step (g : Game) (p : Seat) (a : Action) : Except Error Game := do
  let some h := g.hand | throw .noHand
  return .seated (← h.step p a)

def Game.query (g : Game) (p : Seat) (strategic := false) : Except Error (List Action) := do
  let some h := g.hand | throw .noHand
  h.query p strategic

structure SavedGame where
  dealer : Seat
  score : Scores
  winner : Option Seat
  current : Option Export

def Game.save (g : Game) : SavedGame :=
  ⟨g.dealer, g.score, champion g.score, g.hand.map Hand.save⟩

def loadGame (x : SavedGame) : Except Error Game := do
  unless validScores x.score && x.winner == champion x.score do throw .invalidState
  match x.current with
  | none => newGame x.dealer x.score
  | some e =>
    let h ← restore e
    let g := Game.seated h
    unless g.dealer == x.dealer && g.score true == x.score true &&
      g.score false == x.score false do throw .invalidState
    return g

/-- No private id, even for a face-up card. None is the back of a card. -/
abbrev Seen := Seat × Option Card
def Play.seen (a : Play) : Seen := (a.player, if a.down then none else some a.card.face)

structure Public where
  actor : Option Seat
  stake : Stake
  phase : Phase
  score : Scores
  rounds : List (Seat × Option Seat)
  leader : Seat
  lead : Option Seen
  last : Option Seat

/-- A fold can leave a stale bidder in private storage at stake one.
Public views use the same convention before and after loading. -/
def Hand.publicLast (h : Hand) : Option Seat :=
  match h.phase with
  | .pending _ => h.last
  | _ => if h.stake == .one then none else h.last

def Hand.publicView (h : Hand) : Public :=
  ⟨h.actor, h.stake, h.phase, h.score, h.rounds.map (fun r => (r.leader, r.winner)),
    h.leader, h.lead.map Play.seen, h.publicLast⟩

def Hand.playerView (h : Hand) (p : Seat) := (h.publicView, h.hands p)

/-- The rules also make the turnup and earlier face-up cards public. The Rust
snapshot omits them. Only a full history can recover previous face-up cards. -/
def Hand.table (h : Hand) := (h.turnup, h.publicView, h.plays.map Play.seen)

def Game.view (g : Game) :=
  (g.score, champion g.score, g.dealer, g.actor, g.actor.isSome, g.hand.map Hand.publicView)

def Game.playerView (g : Game) (p : Seat) :=
  (p, g.view, g.hand.map (fun h => h.hands p))

end Truco.Engine
