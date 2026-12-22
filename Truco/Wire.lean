import Truco.Interface
import Lean.Data.Json

/-! JSON adapter for truco-2p-v1. Private exports and public views use
separate encoders. RustWire checks input projection separately from the encoders. -/
namespace Truco.Engine.Wire
open Lean
abbrev Read := Except Error

def field (j : Json) (key : String) := j.getObjValD key
def obj := Json.mkObj
def str (j : Json) : Read String := j.getStr?.mapError fun _ => .invalidState
def num (j : Json) : Read Nat := do
  let n ← j.getNat?.mapError fun _ => Error.invalidState
  if n ≤ 255 then return n else throw .invalidState
def listOf (f : Json → Read α) (j : Json) : Read (List α) := do
  let xs ← j.getArr?.mapError fun _ => Error.invalidState
  xs.toList.mapM f

def optional (f : Json → Read α) (j : Json) : Read (Option α) :=
  if j == .null then .ok none else some <$> f j

def seat (j : Json) : Read Seat := do
  match ← num j with
  | 0 => return true
  | 1 => return false
  | _ => throw .invalidState

def stake (j : Json) : Read Stake := do
  match ← num j with
  | 1 => return .one
  | 3 => return .three
  | 6 => return .six
  | 9 => return .nine
  | 12 => return .twelve
  | _ => throw .invalidState

def pair (f : Json → Read α) (j : Json) : Read (Seat → α) := do
  let a ← f (field j "0")
  let b ← f (field j "1")
  return fun p => if p then a else b

def ranks := ["4","5","6","7","Q","J","K","A","2","3"]
def suits := ["DIAMONDS","SPADES","HEARTS","CLUBS"]

def face (j : Json) : Read Card := do
  let i := ranks.idxOf (← str (field j "rank"))
  let k := suits.idxOf (← str (field j "suit"))
  if a : i < 10 then
    if b : k < 4 then return ⟨⟨i,a⟩,⟨k,b⟩⟩
  throw .invalidState

def held (j : Json) : Read Held := do return ⟨← str (field j "id"), ← face j⟩

def play (j : Json) : Read Play := do
  let d ← match ← str (field j "visibility") with
    | "up" => pure false
    | "down" => pure true
    | _ => throw Error.invalidState
  return ⟨← seat (field j "player"), ← held (field j "card"), d⟩

def round (j : Json) : Read Round := do
  let plays ← match j.getObjVal? "plays" with
    | .ok v => listOf play v
    | .error _ => pure []
  return ⟨← seat (field j "leader"), ← optional seat (field j "winner"), plays⟩

def phase (j : Json) (w : Option Seat) : Read Phase := do
  let bid := field j "pending_raise"
  let pick := field j "pending_decision"
  if bid != .null then
    unless pick == .null && w.isNone do throw .invalidState
    return .pending ⟨← seat (field bid "raised_by"), ← stake (field bid "previous_value"),
      ← stake (field bid "to")⟩
  if pick != .null then
    unless field pick "type" == .str "mao_de_onze" && w.isNone do throw .invalidState
    return .decision (← seat (field pick "player"))
  return (w.map Phase.done).getD .play

def readExport (x : Json) : Read Export := do
  let j := field x "state"
  let cur := field j "current_round"
  let ps ← listOf play (field cur "plays")
  unless ps.length ≤ 1 do throw .invalidState
  let h : Hand := {
    dealer := ← seat (field j "dealer")
    score := ← pair num (field j "score")
    turnup := ← face (field j "turnup")
    hands := ← pair (listOf held) (field j "hands")
    stake := ← stake (field j "hand_value")
    phase := ← phase j (← optional seat (field x "hand_winner"))
    rounds := ← listOf round (field j "completed_rounds")
    lead := ps.head?
    last := ← optional seat (field j "last_raised_by") }
  return ⟨h, ← seat (field cur "leader"), ← optional seat (field j "next_player"),
    ← optional seat (field x "match_winner")⟩

def readGame (j : Json) : Read Game := do
  loadGame ⟨← seat (field j "next_dealer"), ← pair num (field j "score"),
    ← optional seat (field j "winner"), ← optional readExport (field j "current_hand")⟩

def readAction (j : Json) : Read Action := do
  match ← str (field j "type") with
  | "play_face_up" => return .card (← str (field j "card_id")) false
  | "play_face_down" => return .card (← str (field j "card_id")) true
  | "raise" => return .raiseTo (← num (field j "to"))
  | "accept_raise" => return .acceptRaise
  | "fold" => return .fold
  | "accept_eleven" => return .acceptEleven
  | "fold_eleven" => return .foldEleven
  | "concede_hand" => return .concede
  | _ => throw .invalidState

def player (p : Seat) := toJson (if p then 0 else 1 : Nat)
def opt (p : Option Seat) := toJson (p.map player)
def score (s : Scores) := obj [("0",toJson (s true)),("1",toJson (s false))]
def faceFields (c : Card) : List (String × Json) :=
  [("rank",.str ranks[c.rank.val]!), ("suit",.str suits[c.suit.val]!)]
def card (c : Held) := obj (("id",.str c.id) :: faceFields c.face)
def vis (p : Seat) (d : Bool) : List (String × Json) :=
  [("player",player p),("visibility",.str (if d then "down" else "up"))]
def played (a : Play) := obj (vis a.player a.down ++ [("card",card a.card)])
def seen (a : Seen) := obj (vis a.1 a.2.isNone ++
  a.2.toList.map (fun c => ("card",obj (faceFields c))))
def summary (p : Seat) (w : Option Seat) := [("leader",player p),("winner",opt w)]
def completed (r : Round) := obj (summary r.leader r.winner ++
  if r.plays.isEmpty then [] else [("plays",toJson (r.plays.map played))])
def pending : Phase → Json
  | .pending o => obj [("raised_by",player o.bySeat),("previous_value",toJson o.previous.points),
      ("to",toJson o.target.points)]
  | _ => .null
def decision : Phase → Json
  | .decision p => obj [("type",.str "mao_de_onze"),("player",player p)]
  | _ => .null

def common (s : Scores) (k : Stake) (ph : Phase) (actor : Option Seat) (leader : Seat)
    (rounds plays : List Json) :=
  [("score",score s),("hand_value",toJson k.points),("next_player",opt actor),
   ("completed_rounds",toJson rounds),("pending_raise",pending ph),("pending_decision",decision ph),
   ("current_round",obj [("leader",player leader),("plays",toJson plays)])]

def publicJson (v : Public) :=
  let w := match v.phase with | .done p => some p | _ => none
  obj (common v.score v.stake v.phase v.actor v.leader
    (v.rounds.map fun r => obj (summary r.1 r.2)) (v.lead.toList.map seen) ++
    [("last_raised_by",opt v.last),("hand_winner",opt w),("match_winner",opt (champion v.score))])

def exportJson (x : Export) :=
  let h := x.hand
  let hands := obj [("0",toJson ((h.hands true).map card)),("1",toJson ((h.hands false).map card))]
  let state := obj (common h.score h.stake h.phase x.nextPlayer x.leader
    (h.rounds.map completed) (h.lead.toList.map played) ++
    [("turnup",obj (faceFields h.turnup)),("hands",hands),("dealer",player h.dealer)] ++
    h.last.toList.map (fun p => ("last_raised_by",player p)))
  obj [("state",state),("hand_winner",opt h.winner),("match_winner",opt x.matchWinner)]

def saved (g : Game) :=
  let x := g.save
  obj [("next_dealer",player x.dealer),("score",score x.score),("winner",opt x.winner),
    ("current_hand",toJson (x.current.map exportJson))]

def action (a : Action) : Json :=
  let tag (s : String) (args : List (String × Json) := []) := obj (("type",.str s)::args)
  match a with
  | .card i d => tag (if d then "play_face_down" else "play_face_up") [("card_id",.str i)]
  | .raiseTo n => tag "raise" [("to",toJson n)]
  | .acceptRaise => tag "accept_raise"
  | .fold => tag "fold"
  | .acceptEleven => tag "accept_eleven"
  | .foldEleven => tag "fold_eleven"
  | .concede => tag "concede_hand"

def code : Error → String
  | .invalidState => "INVALID_INITIAL_STATE"
  | .handOver => "HAND_ALREADY_DECIDED"
  | .noHand => "NO_ACTIVE_HAND"
  | .inProgress => "HAND_STILL_IN_PROGRESS"
  | .matchOver => "MATCH_ALREADY_DECIDED"
  | .outOfTurn => "ACT_OUT_OF_TURN"
  | .missingCard => "CARD_NOT_IN_HAND"
  | .hideFirst => "HIDE_NOT_ALLOWED_IN_FIRST_ROUND"
  | .cannotRaise => "RAISE_NOT_ALLOWED"
  | .wrongTarget => "INVALID_RAISE_TARGET"
  | .noRaise => "NO_PENDING_RAISE"
  | .noDecision => "NO_PENDING_ELEVEN_DECISION"
  | .raisePending => "RAISE_PENDING"
  | .decisionPending => "DECISION_PENDING"
  | .invalidPlayer => "INVALID_PLAYER"

end Truco.Engine.Wire
