import TrucoRust
import Truco.VerifiedRules

/-! Independently interpreted and compiled score predicates. The parser accepts
only field comparisons, Boolean conjunction/disjunction, and an if/else return
chain selecting an optional seat. Rust `u8` scores map to naturals in this
comparison-only fragment (there is no arithmetic overflow). -/
namespace Truco.VerifiedRulesScore
open Engine Truco.VerifiedRules

inductive Pred where
  | eq (player : Seat) (n : Nat)
  | ge (player : Seat) (n : Nat)
  | both (a b : Pred)
  | either (a b : Pred)
  deriving DecidableEq, Repr

def eval (s : Scores) : Pred → Bool
  | .eq p n => decide (s p = n)
  | .ge p n => decide (s p ≥ n)
  | .both a b => eval s a && eval s b
  | .either a b => eval s a || eval s b

inductive Val where
  | number (n : Nat)
  | truth (b : Bool)
  deriving DecidableEq, Repr

inductive Instr where
  | load (p : Seat)
  | literal (n : Nat)
  | eq | ge | and | or
  deriving DecidableEq, Repr

def compile : Pred → List Instr
  | .eq p n => [.load p,.literal n,.eq]
  | .ge p n => [.load p,.literal n,.ge]
  | .both a b => compile a ++ compile b ++ [.and]
  | .either a b => compile a ++ compile b ++ [.or]

def run (s : Scores) : List Instr → List Val → Option (List Val)
  | [], stack => some stack
  | .load p :: code, stack => run s code (.number (s p) :: stack)
  | .literal n :: code, stack => run s code (.number n :: stack)
  | .eq :: code, .number b :: .number a :: stack => run s code (.truth (decide (a = b)) :: stack)
  | .ge :: code, .number b :: .number a :: stack => run s code (.truth (decide (a ≥ b)) :: stack)
  | .and :: code, .truth b :: .truth a :: stack => run s code (.truth (a && b) :: stack)
  | .or :: code, .truth b :: .truth a :: stack => run s code (.truth (a || b) :: stack)
  | _, _ => none

/-- Universal verified stack-machine lowering. The continuation and preexisting
stack may be arbitrary; compiled comparisons leave exactly their source value. -/
theorem compile_correct (s : Scores) (p : Pred) (tail : List Instr) (stack : List Val) :
    run s (compile p ++ tail) stack = run s tail (.truth (eval s p) :: stack) := by
  induction p generalizing tail stack with
  | eq p n => rfl
  | ge p n => rfl
  | both a b ihA ihB =>
    simp only [compile,List.append_assoc]
    rw [ihA,ihB]
    rfl
  | either a b ihA ihB =>
    simp only [compile,List.append_assoc]
    rw [ihA,ihB]
    rfl

def execute (s : Scores) (program : List Instr) : Option Bool :=
  match run s program [] with
  | some [.truth b] => some b
  | _ => none

theorem execute_correct (s : Scores) (p : Pred) : execute s (compile p) = some (eval s p) := by
  unfold execute
  have h := compile_correct s p [] []
  simpa [run] using congrArg (fun r => match r with | some [.truth b] => some b | _ => none) h

inductive Decision where
  | done (result : Option Seat)
  | choose (test : Pred) (yes : Option Seat) (otherwise : Decision)
  deriving DecidableEq, Repr

def evalDecision (s : Scores) : Decision → Option Seat
  | .done p => p
  | .choose test yes no => if eval s test then yes else evalDecision s no

inductive Code where
  | finish (p : Option Seat)
  | branch (test : List Instr) (yes : Option Seat) (otherwise : Code)
  deriving DecidableEq, Repr

def compileDecision : Decision → Code
  | .done p => .finish p
  | .choose test yes no => .branch (compile test) yes (compileDecision no)

def runDecision (s : Scores) : Code → Option Seat
  | .finish p => p
  | .branch test yes no => if execute s test = some true then yes else runDecision s no

theorem decision_correct (s : Scores) (d : Decision) :
    runDecision s (compileDecision d) = evalDecision s d := by
  induction d with
  | done => rfl
  | choose test yes no ih => simp [compileDecision,runDecision,evalDecision,execute_correct,ih]

private def field : String → Option Seat
  | "zero" => some true
  | "one" => some false
  | _ => none

private def operand (limit : Nat) (token : String) : Option Nat :=
  if token == "MATCH_TARGET" then some limit else decimal token

private def parseAtom (limit : Nat) : List String → Option Pred
  | ["score",".",name,"=","=",n] => return .eq (← field name) (← operand limit n)
  | ["score",".",name,">","=",n] => return .ge (← field name) (← operand limit n)
  | _ => none

/-- The reviewed score predicate grammar consists of an atom or two atoms
with a Boolean connective. Other operators and extra tokens fail closed. -/
def parsePred (limit : Nat) (tokens : List String) : Option Pred :=
  if tokens.length = 6 then parseAtom limit tokens else
  if tokens.length = 14 then do
    let a ← parseAtom limit (tokens.take 6)
    let b ← parseAtom limit (tokens.drop 8)
    match (tokens.drop 6).take 2 with
    | ["&","&"] => some (.both a b)
    | ["|","|"] => some (.either a b)
    | _ => none
  else none

private def parseResult : List String → Option (Option Seat)
  | ["None"] => some none
  | ["Some","(","0",")"] => some (some true)
  | ["Some","(","1",")"] => some (some false)
  | _ => none

/-- A sequence of `if <atom> { <result> } else ...`, ending in a result.
Fuel decreases on each conditional; only complete bodies are accepted. -/
def parseDecision (limit : Nat) : Nat → List String → Option Decision
  | 0, _ => none
  | _+1, ["{","None","}"] => some (.done none)
  | fuel+1, "if" :: rest => do
    let test ← parsePred limit (rest.take 6)
    match rest.drop 6 with
    | "{" :: "Some" :: "(" :: p :: ")" :: "}" :: "else" :: tail =>
      let yes ← parseResult ["Some","(",p,")"]
      let no ← parseDecision limit fuel tail
      return .choose test yes no
    | _ => none
  | _, _ => none

def rulesSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/rules.rs")
def libSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/lib.rs")

def scoreLimit : Option Nat := do
  let tokens ← lex libSource
  let rest ← uniqueAfter ["pub","const","MATCH_TARGET",":","u8","="] tokens
  match rest with
  | n :: ";" :: _ => decimal n
  | _ => none

/-- The covered score functions lie in this source character interval, beginning
at the `score_triggers_eleven_hand` declaration and ending before comparison.
Selecting the interval avoids using the kernel stack for unrelated test code.
The interval still consists solely of bytes from the embedded Rust file, and
all method signatures and complete bodies in it are parsed below. -/
def rulesFragment : String := String.mk ((rulesSource.toList.drop 2723).take 818)

def rulesTokens : Option (List String) := lex rulesFragment

private def scoreBlock (tokens : List String) (name ret : List String) : Option (List String) :=
  blockAfter (["fn"] ++ name ++ ["(","score",":","&","Score",")","-",">"] ++ ret) tokens

def parsedEleven : Option Pred := do
  let limit ← scoreLimit
  let tokens ← rulesTokens
  let body ← scoreBlock tokens ["score_triggers_eleven_hand"] ["bool"]
  parsePred limit body

def parsedBoth : Option Pred := do
  let limit ← scoreLimit
  let tokens ← rulesTokens
  let body ← scoreBlock tokens ["both_players_on_eleven"] ["bool"]
  parsePred limit body

def parsedWinner : Option Decision := do
  let limit ← scoreLimit
  let tokens ← rulesTokens
  let body ← scoreBlock tokens ["score_winner"] ["Option","<","Player",">"]
  parseDecision limit body.length body


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem score_limit : scoreLimit = some 12 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem eleven_parsed : parsedEleven = some (.either (.eq true 11) (.eq false 11)) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem both_parsed : parsedBoth = some (.both (.eq true 11) (.eq false 11)) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem winner_parsed : parsedWinner = some
    (.choose (.ge true 12) (some true) (.choose (.ge false 12) (some false) (.done none))) := by decide

/-- Execution of the compiled source predicate agrees with the existing
Rust-extraction model and hence with Lean's ordinary engine rule. -/
theorem eleven_rule (s : Scores) :
    parsedEleven.bind (fun p => execute s (compile p)) = some (Engine.eleven s) := by
  rw [eleven_parsed]
  simp [execute_correct,eval,Engine.eleven]
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp [a,b,beq_false_of_ne]

theorem both_rule (s : Scores) :
    parsedBoth.bind (fun p => execute s (compile p)) = some (RustExtracted.bothEleven s) := by
  rw [both_parsed]
  simp [execute_correct,eval,RustExtracted.bothEleven]

theorem winner_rule (s : Scores) :
    parsedWinner.map (fun p => runDecision s (compileDecision p)) = some (champion s) := by
  rw [winner_parsed]
  simp [decision_correct,evalDecision,eval,champion]


/-- The interpreted source (as opposed to only its compiled target) agrees
with the existing Rust model for each covered score routine. -/
theorem eleven_source (s : Scores) :
    parsedEleven.map (eval s) = some (RustExtracted.eleven s) := by
  rw [RustEquivalence.eleven_trigger]
  have h := eleven_rule s
  rw [eleven_parsed] at h ⊢
  simpa [execute_correct] using h

theorem both_source (s : Scores) :
    parsedBoth.map (eval s) = some (RustExtracted.bothEleven s) := by
  have h := both_rule s
  rw [both_parsed] at h ⊢
  simpa [execute_correct] using h

theorem winner_source (s : Scores) :
    parsedWinner.map (evalDecision s) = some (RustExtracted.scoreWinner s) := by
  rw [RustEquivalence.score_winner]
  have h := winner_rule s
  rw [winner_parsed] at h ⊢
  simpa [decision_correct] using h

end Truco.VerifiedRulesScore
