import Truco.VerifiedShape
import Truco.VerifiedAction
import Truco.ByteJson
open Truco.RustWire.Shape
open Truco.VerifiedSchema (compile fields)
open Lean Truco.Engine Truco.Engine.Wire

def command (g : Game) (j : Json) : Read Game := do
  match ← str (field j "op") with
  | "init" => newGame (← seat (field j "dealer")) (← pair num (asScore (field j "score")))
  | "load" => return .seated (← restore (← readExport (obj [("state",compile fields 6 .gameState (field j "state"))])))
  | "restore" => readGame (compile fields 6 .matchState (field j "game"))
  | "roundtrip" => readGame (saved g)
  | "start" => g.start (← face (asTurnup (field j "turnup"))) (← pair (listOf held) (asHands (field j "hands")))
  | "act" => g.stepFor (← num (field j "player")) (← Truco.VerifiedAction.decode (field j "action"))
  | "current" => return (← g.stepCurrent (← Truco.VerifiedAction.decode (field j "action"))).2
  | "view" =>
    let _ ← g.playerViewFor (← num (field j "player"))
    return g
  | _ => throw .invalidState

def describe (g : Game) : Json :=
  let actions (r : Read (List Action)) := match r with
    | .ok xs => toJson (xs.map action)
    | .error e => Json.str (code e)
  let query (p : Seat) (s : Bool) := actions (g.query p s)
  let (sc,w,d,next,live,pub) := g.view
  let fields := [("score",score sc),("winner",opt w),("next_dealer",player d),
    ("current_player",opt next),("hand_in_progress",toJson live)]
  let view (p : Seat) := obj (fields ++ [("player",player p),("hand",toJson (g.hand.map fun h =>
    let (v,cs) := h.playerView p
    obj [("public_state",publicJson v),("hand",toJson (cs.map card))]))])
  obj [("view",obj (fields ++ [("hand",toJson (pub.map publicJson))])),
    ("players",toJson [view true,view false]),("saved",saved g),
    ("current",toJson [actions (g.queryCurrent false), actions (g.queryCurrent true)]),
    ("legal",toJson [query true false,query false false]),
    ("strategic",toJson [query true true,query false true])]

private def readExact (input : IO.FS.Stream) (size : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < size do
    let part ← input.read (size - bytes.size).toUSize
    if part.isEmpty then
      if bytes.isEmpty then break
      throw (IO.userError "truncated frame")
    bytes := bytes ++ part
  return bytes

private def readFrame (input : IO.FS.Stream) : IO (Option ByteArray) := do
  let header ← readExact input 4
  if header.isEmpty then return none
  let n := header.foldl (fun acc b => acc * 256 + b.toNat) 0
  let payload ← readExact input n
  unless payload.size == n do throw (IO.userError "truncated frame")
  return some payload

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut g := Game.waiting true (fun _ => 0)
  repeat
    let frame ← if args == ["frames"] then readFrame input else do
      let line ← input.getLine
      pure (if line.isEmpty then none else some line.toUTF8)
    let some bytes := frame | break
    let j := (Truco.ByteJson.parse bytes).getD .null
    let mut err := Json.null
    match command g j with
    | .ok next => g := next
    | .error e => err := .str (code e)
    output.putStrLn (obj [("error",err),("result",describe g)]).compress
    output.flush
