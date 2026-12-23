import TrucoRust
import Truco.RustDispatch

/-! A kernel-computed parser for the restricted Rust action dispatcher. The
accepted grammar is a guard call followed by a match with one arm per line;
method calls have the exact typed argument forms below. The parser verifies its
inferred syntax by rendering its tokens back, rather than trusting a Python
parser. The enclosing Rust file is located by unique exact function header and
closing indentation; this is not a full Rust lexer or compiler. -/
namespace Truco.VerifiedDispatch
open Engine

inductive Tag where
  | up | down | raise | acceptRaise | fold | acceptEleven | foldEleven | concede
  deriving DecidableEq, Repr

structure Pattern where
  tag : Tag
  binder : Option String
  deriving DecidableEq, Repr

inductive Call where
  | play (boundId : String) (down : Bool)
  | raise (boundTo : String)
  | acceptRaise | fold | acceptEleven | foldEleven | concede
  deriving DecidableEq, Repr

structure Arm where
  pattern : Pattern
  call : Call
  deriving DecidableEq, Repr

structure Guard where
  decided : Error
  inactive : Error
  deriving DecidableEq, Repr

structure Program where
  guard : Guard
  arms : List Arm
  deriving DecidableEq, Repr

-- Each punctuation mark is a token. Identifiers use Rust's ASCII identifier
-- subset. Other text is retained as punctuation and cannot be silently erased.
def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

def lexAux : List Char → List Char → List String
  | [], acc => if acc.isEmpty then [] else [String.mk acc.reverse]
  | c :: cs, acc =>
    if identChar c then lexAux cs (c :: acc)
    else
      let headTokens := if acc.isEmpty then [] else [String.mk acc.reverse]
      headTokens ++ (if c.isWhitespace then [] else [String.mk [c]]) ++ lexAux cs []

def tokens (s : String) : List String := lexAux s.toList []

def tagName : Tag → String
  | .up => "PlayFaceUp" | .down => "PlayFaceDown" | .raise => "Raise"
  | .acceptRaise => "AcceptRaise" | .fold => "Fold" | .acceptEleven => "AcceptEleven"
  | .foldEleven => "FoldEleven" | .concede => "ConcedeHand"

def readTag : String → Option Tag
  | "PlayFaceUp" => some .up | "PlayFaceDown" => some .down | "Raise" => some .raise
  | "AcceptRaise" => some .acceptRaise | "Fold" => some .fold | "AcceptEleven" => some .acceptEleven
  | "FoldEleven" => some .foldEleven | "ConcedeHand" => some .concede | _ => none

def bindingValid (p : Pattern) : Bool :=
  match p.tag with
  | .up | .down => p.binder == some "card_id"
  | .raise => p.binder == some "to"
  | _ => p.binder.isNone

def renderPattern (p : Pattern) : List String :=
  ["Action", ":", ":", tagName p.tag] ++
    (match p.binder with | none => [] | some x => ["{",x,"}"])

def renderCall : Call → List String
  | .play id down => ["apply_play","(","player",",",id,",","Visibility",":",":",if down then "Down" else "Up",")"]
  | .raise to => ["apply_raise","(","player",",","*",to,")"]
  | .acceptRaise => ["apply_accept_raise","(",")"]
  | .fold => ["apply_fold","(",")"]
  | .acceptEleven => ["apply_accept_eleven","(",")"]
  | .foldEleven => ["apply_fold_eleven","(",")"]
  | .concede => ["apply_concede_hand","(","player",")"]

def renderArm (a : Arm) : List String :=
  renderPattern a.pattern ++ ["=",">","self","."] ++ renderCall a.call ++ [","]

def inferPattern : List String → Option Pattern
  | "Action" :: ":" :: ":" :: name :: "{" :: bound :: "}" :: _ =>
    (readTag name).map (fun t => ⟨t,some bound⟩)
  | "Action" :: ":" :: ":" :: name :: _ => (readTag name).map (fun t => ⟨t,none⟩)
  | _ => none

def inferCall : List String → Option Call
  | "apply_play" :: "(" :: "player" :: "," :: id :: "," :: "Visibility" :: ":" :: ":" :: "Up" :: ")" :: _ => some (.play id false)
  | "apply_play" :: "(" :: "player" :: "," :: id :: "," :: "Visibility" :: ":" :: ":" :: "Down" :: ")" :: _ => some (.play id true)
  | "apply_raise" :: "(" :: "player" :: "," :: "*" :: to :: ")" :: _ => some (.raise to)
  | "apply_accept_raise" :: _ => some .acceptRaise
  | "apply_fold" :: _ => some .fold
  | "apply_accept_eleven" :: _ => some .acceptEleven
  | "apply_fold_eleven" :: _ => some .foldEleven
  | "apply_concede_hand" :: _ => some .concede
  | _ => none

/-- Return the exact remaining tokens only when the given prefix matches. -/
def consume (headTokens input : List String) : Option (List String) :=
  if input.take headTokens.length = headTokens ∧ headTokens.length ≤ input.length then
    some (input.drop headTokens.length)
  else none

theorem consume_sound {p input rest : List String} (parsed : consume p input = some rest) : input = p ++ rest := by
  unfold consume at parsed
  split at parsed
  · rename_i h
    have e := congrArg (fun x => x.getD []) parsed
    simp at e
    calc
      input = input.take p.length ++ input.drop p.length := (List.take_append_drop p.length input).symm
      _ = p ++ rest := by rw [e,h.1]
  · contradiction

/-- The parser checks all original tokens against the inferred AST and also
checks that a shorthand payload binding is a field of that action variant. -/
def parseArm (ts : List String) : Option Arm := do
  let p ← inferPattern ts
  let rhs ← consume (renderPattern p ++ ["=",">","self","."]) ts
  let c ← inferCall rhs
  let arm := Arm.mk p c
  if bindingValid p ∧ ts = renderArm arm then some arm else none

theorem parseArm_sound {ts : List String} {a : Arm} (parsed : parseArm ts = some a) :
    ts = renderArm a ∧ bindingValid a.pattern = true := by
  unfold parseArm at parsed
  cases p : inferPattern ts <;> simp [p,Option.bind] at parsed
  rename_i pat
  cases r : consume (renderPattern pat ++ ["=",">","self","."]) ts <;> simp [r,Option.bind] at parsed
  rename_i rhs
  cases c : inferCall rhs <;> simp [c,Option.bind] at parsed
  exact ⟨parsed.2 ▸ parsed.1.2,parsed.2 ▸ parsed.1.1⟩

-- Error names are parsed rather than hard-wired to the guard positions.
def readGuardError : String → Option Error
  | "HandAlreadyDecided" => some .handOver
  | "ActOutOfTurn" => some .outOfTurn
  | _ => none

def guardErrorName : Error → String
  | .handOver => "HandAlreadyDecided"
  | .outOfTurn => "ActOutOfTurn"
  | _ => "<unsupported>"

def guardStart : List String := tokens "if self.hand_winner.is_some() { return Err(EngineError::"
def guardMiddle : List String := tokens "); } match self.state.next_player { Some(expected) if expected == player => Ok(()), _ => Err(EngineError::"
def guardEnd : List String := tokens "), }"

def renderGuard (g : Guard) : List String :=
  guardStart ++ [guardErrorName g.decided] ++ guardMiddle ++ [guardErrorName g.inactive] ++ guardEnd

def parseGuard (ts : List String) : Option Guard := do
  let afterStart ← consume guardStart ts
  let decidedName ← afterStart.head?
  let decided ← readGuardError decidedName
  let afterMiddle ← consume guardMiddle afterStart.tail
  let inactiveName ← afterMiddle.head?
  let inactive ← readGuardError inactiveName
  let g := Guard.mk decided inactive
  if ts = renderGuard g then some g else none

private theorem option_checked {α β : Type} (x : Option α) (f : α → Option β) {b : β}
    (eq : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp_all

theorem parseGuard_sound {ts : List String} {g : Guard} (parsed : parseGuard ts = some g) : ts = renderGuard g := by
  unfold parseGuard at parsed
  obtain ⟨a,_,rest⟩ := option_checked _ _ parsed
  obtain ⟨d,_,rest⟩ := option_checked _ _ rest
  obtain ⟨e,_,rest⟩ := option_checked _ _ rest
  obtain ⟨m,_,rest⟩ := option_checked _ _ rest
  obtain ⟨i,_,rest⟩ := option_checked _ _ rest
  obtain ⟨ie,_,rest⟩ := option_checked _ _ rest
  dsimp at rest
  by_cases eq : ts = renderGuard ⟨e,ie⟩ <;> simp [eq] at rest
  exact rest ▸ eq

/-- Structural prefix recognition and search. Avoids relying on an opaque
runtime string-splitting implementation for the kernel computation. -/
def consumeChars : List Char → List Char → Option (List Char)
  | [], input => some input
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then consumeChars as bs else none

def seekChars (needle : List Char) : List Char → Option (List Char)
  | [] => none
  | c :: cs => match consumeChars needle (c :: cs) with
    | some rest => some rest
    | none => seekChars needle cs

def untilChars (needle : List Char) : List Char → List Char → Option (List Char)
  | [], _ => none
  | c :: cs, acc => match consumeChars needle (c :: cs) with
    | some _ => some acc.reverse
    | none => untilChars needle cs (c :: acc)

theorem consumeChars_sound {needle input rest : List Char} (ok : consumeChars needle input = some rest) :
    input = needle ++ rest := by
  induction needle generalizing input with
  | nil => simp [consumeChars] at ok; simp [ok]
  | cons a as ih =>
    cases input with
    | nil => simp [consumeChars] at ok
    | cons b bs =>
      simp only [consumeChars] at ok
      by_cases eq : a = b <;> simp [eq] at ok
      subst b; simp [ih ok]

theorem seekChars_sound {needle input rest : List Char} (ok : seekChars needle input = some rest) :
    ∃ before, input = before ++ needle ++ rest := by
  induction input with
  | nil => simp [seekChars] at ok
  | cons c cs ih =>
    simp only [seekChars] at ok
    cases prefixResult : consumeChars needle (c :: cs) <;> simp [prefixResult] at ok
    · obtain ⟨before,eq⟩ := ih ok
      exact ⟨c :: before,by simp [eq]⟩
    · subst rest
      exact ⟨[],by simpa using consumeChars_sound prefixResult⟩

theorem untilChars_sound {needle input accumulator body : List Char}
    (ok : untilChars needle input accumulator = some body) :
    ∃ rest, accumulator.reverse ++ input = body ++ needle ++ rest := by
  induction input generalizing accumulator with
  | nil => simp [untilChars] at ok
  | cons c cs ih =>
    simp only [untilChars] at ok
    cases prefixResult : consumeChars needle (c :: cs) <;> simp [prefixResult] at ok
    · obtain ⟨rest,eq⟩ := ih ok
      exact ⟨rest,by simpa [List.append_assoc] using eq⟩
    · subst body
      exact ⟨_,by rw [consumeChars_sound prefixResult,List.append_assoc]⟩

/-- The method's unique full signature and closing indentation identify its
body in the checked Rust source layout. Lean computes this from the real file. -/
def functionBody (source header : String) : Option (List Char) := do
  let after ← seekChars header.toList source.toList
  if (seekChars header.toList after).isSome then none else
    untilChars "\n    }".toList after []

/-- Successful body location supplies an exact contiguous decomposition of
the original source characters, including both signature and closing delimiter. -/
theorem functionBody_sound {source header : String} {body : List Char}
    (ok : functionBody source header = some body) :
    ∃ before after, source.toList = before ++ header.toList ++ body ++ "\n    }".toList ++ after := by
  unfold functionBody at ok
  obtain ⟨tail,found,ok⟩ := option_checked _ _ ok
  have decomp := seekChars_sound found
  obtain ⟨before,eq⟩ := decomp
  by_cases duplicate : (seekChars header.toList tail).isSome = true
  · rw [if_pos duplicate] at ok
    contradiction
  · rw [if_neg duplicate] at ok
    obtain ⟨after,bodyEq⟩ := untilChars_sound (accumulator := []) ok
    simp only [List.reverse_nil,List.nil_append] at bodyEq
    refine ⟨before,after,?_⟩
    calc
      source.toList = before ++ header.toList ++ tail := eq
      _ = before ++ header.toList ++ body ++ "\n    }".toList ++ after := by rw [bodyEq]; simp [List.append_assoc]

def applyHeader : String := "\n    pub fn apply_action(&mut self, player: Player, action: &Action) -> Result<(), EngineError> {\n"
def guardHeader : String := "\n    fn ensure_active_turn(&self, player: Player) -> Result<(), EngineError> {\n"

def splitLines : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | '\n' :: cs, acc => acc.reverse :: splitLines cs []
  | c :: cs, acc => splitLines cs (c :: acc)

def bodyLines (body : List Char) : List (List String) :=
  ((splitLines body []).map (fun line => lexAux line [])).filter (!·.isEmpty)

def applyPrelude : List (List String) := [tokens "self.ensure_active_turn(player)?;",tokens "match action {"]

def parseArms (ls : List (List String)) : Option (List Arm) :=
  let armLines := ls.dropLast
  if ls.getLast? = some ["}"] then armLines.mapM parseArm else none

def parseProgram (source : String) : Option Program := do
  let guardBody ← functionBody source guardHeader
  let guard ← parseGuard (bodyLines guardBody).flatten
  let applyBody ← functionBody source applyHeader
  let lines := bodyLines applyBody
  if lines.take 2 = applyPrelude then
    let arms ← parseArms (lines.drop 2)
    some ⟨guard,arms⟩
  else none

private theorem parseArmList_sound {ls : List (List String)} {arms : List Arm}
    (ok : ls.mapM parseArm = some arms) :
    ls = arms.map renderArm ∧ ∀ a ∈ arms, bindingValid a.pattern = true := by
  induction ls generalizing arms with
  | nil => simp at ok; subst arms; simp
  | cons line ls ih =>
    simp only [List.mapM_cons] at ok
    obtain ⟨a,first,ok⟩ := option_checked _ _ ok
    obtain ⟨rest,remaining,ok⟩ := option_checked _ _ ok
    have eq : a :: rest = arms := by simpa using ok
    subst arms
    obtain ⟨firstEq,binding⟩ := parseArm_sound first
    obtain ⟨restEq,valid⟩ := ih remaining
    simp [firstEq,restEq,binding,valid] <;> exact valid

theorem parseArms_sound {ls : List (List String)} {arms : List Arm} (ok : parseArms ls = some arms) :
    ls = arms.map renderArm ++ [["}"]] ∧ ∀ a ∈ arms, bindingValid a.pattern = true := by
  unfold parseArms at ok
  by_cases last : ls.getLast? = some ["}"] <;> simp [last] at ok
  obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
  rw [eq] at ok
  simp at ok
  obtain ⟨preEq,valid⟩ := parseArmList_sound ok
  exact ⟨by rw [eq,preEq],valid⟩

/-- Every accepted source program has exactly the rendered guard and match
body, and every source pattern binds precisely its declared action field.
The statement is over the parser's line-token grammar, with no premise about
a particular engine revision or expected route table. -/
theorem parseProgram_sound {source : String} {program : Program} (ok : parseProgram source = some program) :
    ∃ guardBody applyBody,
      functionBody source guardHeader = some guardBody ∧
      functionBody source applyHeader = some applyBody ∧
      (bodyLines guardBody).flatten = renderGuard program.guard ∧
      bodyLines applyBody = applyPrelude ++ program.arms.map renderArm ++ [["}"]] ∧
      ∀ a ∈ program.arms, bindingValid a.pattern = true := by
  unfold parseProgram at ok
  obtain ⟨gb,guardFound,ok⟩ := option_checked _ _ ok
  obtain ⟨g,parsedGuard,ok⟩ := option_checked _ _ ok
  obtain ⟨ab,applyFound,ok⟩ := option_checked _ _ ok
  by_cases prelude : (bodyLines ab).take 2 = applyPrelude <;> simp [prelude] at ok
  obtain ⟨arms,parsedArms,eq⟩ := option_checked _ _ ok
  have programEq : Program.mk g arms = program := by simpa using eq
  subst program
  obtain ⟨rest,valid⟩ := parseArms_sound parsedArms
  refine ⟨gb,ab,guardFound,applyFound,parseGuard_sound parsedGuard,?_,valid⟩
  calc
    bodyLines ab = (bodyLines ab).take 2 ++ (bodyLines ab).drop 2 := (List.take_append_drop _ _).symm
    _ = applyPrelude ++ arms.map renderArm ++ [["}"]] := by rw [prelude,rest]; simp [List.append_assoc]

/-- The actual neighboring engine source (the checked candidate and the
published pin share these two method bodies). No generated Python tokens are
used by this definition. -/
def engineSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/engine.rs")

def actualProgram : Program := ⟨⟨.handOver,.outOfTurn⟩,[
  ⟨⟨.up,some "card_id"⟩,.play "card_id" false⟩,
  ⟨⟨.down,some "card_id"⟩,.play "card_id" true⟩,
  ⟨⟨.raise,some "to"⟩,.raise "to"⟩,
  ⟨⟨.acceptRaise,none⟩,.acceptRaise⟩,
  ⟨⟨.fold,none⟩,.fold⟩,
  ⟨⟨.acceptEleven,none⟩,.acceptEleven⟩,
  ⟨⟨.foldEleven,none⟩,.foldEleven⟩,
  ⟨⟨.concede,none⟩,.concede⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The kernel reduces the parser on the Rust text and checks the exact AST. -/
theorem parsed_engine_source : parseProgram engineSource = some actualProgram := by decide

end Truco.VerifiedDispatch
