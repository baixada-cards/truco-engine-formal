import Truco.RustWire
namespace Truco.VerifiedSchema
open Lean

inductive Name where
  | turnup | card | playedCard | completedRound | currentRound | hands
  | score | pendingRaise | pendingDecision | gameState | engineState | matchState

def Name.text : Name → String
  | .turnup => "Turnup"
  | .card => "Card"
  | .playedCard => "PlayedCard"
  | .completedRound => "CompletedRound"
  | .currentRound => "CurrentRound"
  | .hands => "Hands"
  | .score => "Score"
  | .pendingRaise => "PendingRaise"
  | .pendingDecision => "PendingDecision"
  | .gameState => "GameState"
  | .engineState => "EngineState"
  | .matchState => "MatchState"

inductive Ty where
  | player | byte | arcStr | rank | suit | visibility | decision
  | named (n : Name)
  | opt (t : Ty)
  | vec (n : Name) (two : Bool)

def Ty.text : Ty → String
  | .player => "Player"
  | .byte => "u8"
  | .arcStr => "Arc<str>"
  | .rank => "Rank"
  | .suit => "Suit"
  | .visibility => "Visibility"
  | .decision => "PendingDecisionKind"
  | .named n => n.text
  | .opt t => "Option<" ++ t.text ++ ">"
  | .vec n two => "SmallVec<[" ++ n.text ++ (if two then "; 2]>" else "; 3]>")

inductive Attr where
  | plain | rename (key : String) | defaulted | skipEmpty | skipNone

def Attr.text : Attr → String
  | .plain => ""
  | .rename name => "    #[serde(rename = \"" ++ name ++ "\")]\n"
  | .defaulted => "    #[serde(default)]\n"
  | .skipEmpty => "    #[serde(default, skip_serializing_if = \"SmallVec::is_empty\")]\n"
  | .skipNone => "    #[serde(default, skip_serializing_if = \"Option::is_none\")]\n"

structure Field where
  name : String
  ty : Ty
  attr : Attr

def Field.key (f : Field) := match f.attr with
  | .rename k => k
  | _ => f.name

def Field.required (f : Field) := match f.attr with
  | .plain | .rename _ => true
  | _ => false

def fields : Name → List Field
  | .turnup => [⟨"rank",.rank,.plain⟩,⟨"suit",.suit,.plain⟩]
  | .card => [⟨"id",.arcStr,.plain⟩,⟨"rank",.rank,.plain⟩,⟨"suit",.suit,.plain⟩]
  | .playedCard => [⟨"player",.player,.plain⟩,⟨"visibility",.visibility,.plain⟩,⟨"card",.named .card,.plain⟩]
  | .completedRound => [⟨"leader",.player,.plain⟩,⟨"winner",.opt .player,.plain⟩,⟨"plays",.vec .playedCard true,.skipEmpty⟩]
  | .currentRound => [⟨"leader",.player,.plain⟩,⟨"plays",.vec .playedCard true,.plain⟩]
  | .hands => [⟨"zero",.vec .card false,.rename "0"⟩,⟨"one",.vec .card false,.rename "1"⟩]
  | .score => [⟨"zero",.byte,.rename "0"⟩,⟨"one",.byte,.rename "1"⟩]
  | .pendingRaise => [⟨"raised_by",.player,.plain⟩,⟨"to",.byte,.plain⟩,⟨"previous_value",.byte,.plain⟩]
  | .pendingDecision => [⟨"kind",.decision,.rename "type"⟩,⟨"player",.player,.plain⟩]
  | .gameState => [⟨"dealer",.player,.plain⟩,⟨"next_player",.opt .player,.plain⟩,
      ⟨"score",.named .score,.plain⟩,⟨"hand_value",.byte,.plain⟩,⟨"turnup",.named .turnup,.plain⟩,
      ⟨"hands",.named .hands,.plain⟩,⟨"completed_rounds",.vec .completedRound false,.plain⟩,
      ⟨"current_round",.named .currentRound,.plain⟩,⟨"last_raised_by",.opt .player,.skipNone⟩,
      ⟨"pending_raise",.opt (.named .pendingRaise),.plain⟩,
      ⟨"pending_decision",.opt (.named .pendingDecision),.defaulted⟩]
  | .engineState => [⟨"state",.named .gameState,.plain⟩,⟨"hand_winner",.opt .player,.plain⟩,
      ⟨"match_winner",.opt .player,.plain⟩]
  | .matchState => [⟨"next_dealer",.player,.plain⟩,⟨"score",.named .score,.plain⟩,
      ⟨"winner",.opt .player,.plain⟩,⟨"current_hand",.opt (.named .engineState),.plain⟩]

def render (n : Name) : String :=
  let hash := match n with | .card | .turnup => "Hash, " | _ => ""
  let doc := match n with
    | .card => "    /// Stable identifier used by actions to address the card. `Arc<str>` so\n    /// cloning a card (the solver clones an `Engine` per tree node) bumps a\n    /// refcount instead of reallocating; serializes as a plain JSON string.\n"
    | _ => ""
  "#[derive(Debug, Clone, PartialEq, Eq, " ++ hash ++ "Serialize, Deserialize)]\npub struct " ++
  n.text ++ " {\n" ++ doc ++ String.join ((fields n).map fun f =>
    f.attr.text ++ "    pub " ++ f.name ++ ": " ++ f.ty.text ++ ",\n") ++ "}\n"

end Truco.VerifiedSchema
