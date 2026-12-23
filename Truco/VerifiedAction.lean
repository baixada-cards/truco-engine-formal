import TrucoRust
import Truco.RustWire
namespace Truco.VerifiedAction
open Engine Lean
open Engine.Wire (Read field str num)

inductive Variant where
  | up | down | raise | accept | fold | eleven | decline | concede

def Variant.declaration : Variant → String
  | .up => "PlayFaceUp { card_id: Arc<str> }"
  | .down => "PlayFaceDown { card_id: Arc<str> }"
  | .raise => "Raise { to: u8 }"
  | .accept => "AcceptRaise"
  | .fold => "Fold"
  | .eleven => "AcceptEleven"
  | .decline => "FoldEleven"
  | .concede => "ConcedeHand"

abbrev Cases := List (String × Variant)
def variants : Cases :=
  [("play_face_up",.up), ("play_face_down",.down), ("raise",.raise),
   ("accept_raise",.accept), ("fold",.fold), ("accept_eleven",.eleven),
   ("fold_eleven",.decline), ("concede_hand",.concede)]

def render (cases : Cases) : String :=
  "use serde::{Deserialize, Serialize};\nuse std::sync::Arc;\n\n/// Canonical action contract shared across implementations.\n#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]\n#[serde(tag = \"type\")]\npub enum Action {\n" ++
  String.join (cases.map fun (tag,v) =>
    "    #[serde(rename = \"" ++ tag ++ "\")]\n    " ++ v.declaration ++ ",\n") ++
  "}\n\nimpl Action {\n    pub fn is_strategic(&self) -> bool {\n        !matches!(self, Self::ConcedeHand)\n    }\n}\n"

def source := include_str (Truco.RustInputs.root / "crates/truco-engine/src/actions.rs")
set_option maxRecDepth 5000 in
theorem source_eq : source = render variants := by rfl

def payload (j : Json) : Variant → Read Action
  | .up => do return .card (← str (field j "card_id")) false
  | .down => do return .card (← str (field j "card_id")) true
  | .raise => do return .raiseTo (← num (field j "to"))
  | .accept => .ok .acceptRaise
  | .fold => .ok .fold
  | .eleven => .ok .acceptEleven
  | .decline => .ok .foldEleven
  | .concede => .ok .concede

def interpret (cases : Cases) (j : Json) (key : String) : Read Action :=
  match cases.find? (fun a => key == a.1) with
  | none => .error .invalidState
  | some (_,v) => payload j v

def compile : Cases → Json → String → Read Action
  | [], _, _ => .error .invalidState
  | (tag,v) :: rest, j, key =>
    if key = tag then payload j v else compile rest j key

theorem correct (cases : Cases) (j : Json) (key : String) :
    compile cases j key = interpret cases j key := by
  induction cases with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨tag,v⟩
    by_cases h : key = tag <;>
      simp [interpret,compile,List.find?_cons,h,ih,beq_false_of_ne]

def decode (j : Json) : Read Action := do
  compile variants j (← str (field j "type"))

theorem decoder_eq (j : Json) : decode j = Wire.readAction j := by
  unfold decode Wire.readAction
  cases e : str (field j "type") with
  | error => rfl
  | ok tag =>
    simp only [Bind.bind, Except.bind]
    split <;> simp_all [compile,variants,payload,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]

end Truco.VerifiedAction
