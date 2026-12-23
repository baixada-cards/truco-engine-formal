import TrucoRust
import Truco.RustEquivalence

/-! A kernel-reducible source parser and verified match-table compiler for a
restricted Rust fragment. The source semantics interprets ordered match arms
on variant names, whereas the compiler produces index-addressed result lists.
The Rust grammar supported here is deliberately small. Source declarations
outside the covered enum and methods are not interpreted. -/
namespace Truco.VerifiedRules

open Engine

inductive LexMode where
  | normal | line | block | quoted | escaped
  deriving DecidableEq, Repr

private def nameChar (c : Char) := c.isAlphanum || c == '_'

private def flush (word : List Char) (out : List String) : List String :=
  if word.isEmpty then out else String.mk word.reverse :: out

/-- Fuel is the source character count plus one. A character or pair of
characters is consumed on every iteration. Comments and quoted literals
cannot supply declaration or match tokens. -/
private def lexAux : Nat → List Char → LexMode → List Char → List String → Option (List String)
  | 0, _, _, _, _ => none
  | _+1, [], .normal, word, out => some (flush word out).reverse
  | _+1, [], .line, _, out => some out.reverse
  | _+1, [], _, _, _ => none
  | n+1, '/' :: '/' :: cs, .normal, word, out => lexAux n cs .line [] (flush word out)
  | n+1, '/' :: '*' :: cs, .normal, word, out => lexAux n cs .block [] (flush word out)
  | n+1, '*' :: '/' :: cs, .block, _, out => lexAux n cs .normal [] out
  | n+1, '\n' :: cs, .line, _, out => lexAux n cs .normal [] out
  | n+1, '"' :: cs, .normal, word, out => lexAux n cs .quoted [] ("$literal" :: flush word out)
  | n+1, '"' :: cs, .quoted, _, out => lexAux n cs .normal [] out
  | n+1, '\\' :: cs, .quoted, _, out => lexAux n cs .escaped [] out
  | n+1, _ :: cs, .escaped, _, out => lexAux n cs .quoted [] out
  | n+1, c :: cs, .normal, word, out =>
    if nameChar c then lexAux n cs .normal (c :: word) out
    else if c.isWhitespace then lexAux n cs .normal [] (flush word out)
    else lexAux n cs .normal [] (String.singleton c :: flush word out)
  | n+1, _ :: cs, mode, _, out => lexAux n cs mode [] out

def lex (source : String) : Option (List String) :=
  lexAux (source.toList.length + 1) source.toList .normal [] []

private def occurrences (header : List String) : List String → List (List String)
  | [] => []
  | token :: tokens =>
    let rest := occurrences header tokens
    if header.isPrefixOf (token :: tokens) then (token :: tokens).drop header.length :: rest else rest

def uniqueAfter (header tokens : List String) : Option (List String) :=
  match occurrences header tokens with
  | [suffix] => some suffix
  | _ => none

private def blockAux : List String → Nat → List String → Option (List String × List String)
  | [], _, _ => none
  | "}" :: rest, 1, acc => some (acc.reverse,rest)
  | "}" :: rest, n+2, acc => blockAux rest (n+1) ("}" :: acc)
  | "{" :: rest, n, acc => blockAux rest (n+1) ("{" :: acc)
  | token :: rest, n, acc => blockAux rest n (token :: acc)

def blockAfter (header tokens : List String) : Option (List String) := do
  let rest ← uniqueAfter (header ++ ["{"]) tokens
  return (← blockAux rest 1 []).1

/-- The covered enum grammar is a sequence of serde-renamed unit variants.
The quoted attribute itself is ignored, but constructor names and declaration
order are parsed from the source. -/
private def enumVariants : List String → Option (List String)
  | [] => some []
  | "#" :: "[" :: "serde" :: "(" :: "rename" :: "=" :: "$literal" :: ")" :: "]" :: name :: "," :: tail =>
    (enumVariants tail).map (name :: ·)
  | _ => none

inductive Rhs where
  | numeral (n : Nat)
  | constructor (name : String)
  deriving DecidableEq, Repr

abbrev Arm := String × Rhs

private def decimalAux : List Char → Nat → Option Nat
  | [], n => some n
  | c :: cs, n =>
    if '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat then
      decimalAux cs (n * 10 + (c.toNat - '0'.toNat))
    else none

def decimal (s : String) : Option Nat :=
  if s.toList.isEmpty then none else decimalAux s.toList 0

private def parseArms : List String → Option (List Arm)
  | [] => some []
  | "Self" :: ":" :: ":" :: constructor :: "=" :: ">" :: "Self" :: ":" :: ":" :: rhs :: "," :: rest =>
    (parseArms rest).map ((constructor,.constructor rhs) :: ·)
  | "Self" :: ":" :: ":" :: constructor :: "=" :: ">" :: rhs :: "," :: rest => do
    let n ← decimal rhs
    return (constructor,.numeral n) :: (← parseArms rest)
  | _ => none

structure Table where
  domain : List String
  arms : List Arm
  deriving DecidableEq, Repr

/-- A method must have one exact `match self` expression and no other code.
The enum and impl are looked up separately, with unique declaration matches. -/
def parseTable (tokens : List String) (ty method resultType : String) : Option Table := do
  let variants ← enumVariants (← blockAfter ["pub","enum",ty] tokens)
  let implementation ← blockAfter ["impl",ty] tokens
  let body ← blockAfter ["pub","fn",method,"(","self",")","-",">",resultType] implementation
  match body with
  | "match" :: "self" :: "{" :: rest =>
    let (arms,tail) ← blockAux rest 1 []
    if !tail.isEmpty then none else do
      let rows ← parseArms arms
      if rows.map Prod.fst == variants then some ⟨variants,rows⟩ else none
  | _ => none

/-- Independent ordered-arm source semantics, in terms of constructor names. -/
def evalRows (name : String) : List Arm → Option Rhs
  | [] => none
  | (key,result) :: rest => if name = key then some result else evalRows name rest

/-- Encode source expressions at the boundary to the numeric target. -/
def encodeRhs (constructors : List String) : Rhs → Option Nat
  | .numeral n => some n
  | .constructor name => constructors.idxOf? name

def source (t : Table) (name : String) : Option Nat :=
  (evalRows name t.arms).bind (encodeRhs t.domain)

/-- Compile an ordered source dispatch table into a numeric table indexed by
its enum declaration order. Missing arms or unknown result variants retain
an explicit failure value. -/
def compile (t : Table) : List (Option Nat) :=
  t.domain.map (fun name =>
    (t.arms.find? (fun arm => arm.1 == name)).bind (fun arm => encodeRhs t.domain arm.2))

private theorem find_arms (name : String) (arms : List Arm) :
    (arms.find? (fun arm => arm.1 == name)).map Prod.snd = evalRows name arms := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    rcases arm with ⟨key,rhs⟩
    by_cases e : name = key
    · subst key; simp [evalRows,List.find?_cons]
    · have ne : key ≠ name := Ne.symm e
      simp [evalRows,List.find?_cons,beq_false_of_ne ne,e,ih]

private theorem compiled_entry (t : Table) (name : String) :
    (t.arms.find? (fun arm => arm.1 == name)).bind (fun arm => encodeRhs t.domain arm.2) = source t name := by
  unfold source
  rw [← find_arms]
  cases t.arms.find? (fun arm => arm.1 == name) <;> rfl

def target (t : Table) (index : Nat) : Option Nat := (compile t)[index]?.join

/-- Compiler correctness for any parsed or hand-constructed table, any input
index, any ordering, and partial or total source dispatch. -/
theorem compile_correct (t : Table) (index : Nat) :
    target t index = (t.domain[index]?).bind (source t) := by
  unfold target compile
  rw [List.getElem?_map]
  cases e : t.domain[index]? with
  | none => rfl
  | some name => exact compiled_entry t name

/-- These are the exact source bytes supplied to the parser by Lean itself. -/
def cardsSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/cards.rs")

def cardTokens : Option (List String) := lex cardsSource

def rankTable : Option Table := cardTokens.bind (fun tokens => parseTable tokens "Rank" "index" "usize")
def nextTable : Option Table := cardTokens.bind (fun tokens => parseTable tokens "Rank" "next_for_manilha" "Self")
def suitTable : Option Table := cardTokens.bind (fun tokens => parseTable tokens "Suit" "manilha_strength" "usize")


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem rank_compiles : rankTable.map compile = some ([0,1,2,3,4,5,6,7,8,9].map some) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem next_compiles : nextTable.map compile = some ([1,2,3,4,5,6,7,8,9,0].map some) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem suit_compiles : suitTable.map compile = some ([0,1,2,3].map some) := by decide


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem rank_domain : rankTable.map Table.domain = some
    ["Four","Five","Six","Seven","Queen","Jack","King","Ace","Two","Three"] := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem next_domain : nextTable.map Table.domain = some
    ["Four","Five","Six","Seven","Queen","Jack","King","Ace","Two","Three"] := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem suit_domain : suitTable.map Table.domain = some ["Diamonds","Spades","Hearts","Clubs"] := by decide

/-- Execute parsed Rust using its constructor-name dispatch semantics. -/
def sourceAt (parsed : Option Table) (index : Nat) : Option Nat :=
  parsed.bind (fun t => t.domain[index]?.bind (source t))

def compiledAt (parsed : Option Table) (index : Nat) : Option Nat :=
  parsed.bind (fun t => target t index)

theorem source_target (parsed : Option Table) (index : Nat) :
    sourceAt parsed index = compiledAt parsed index := by
  cases parsed with
  | none => rfl
  | some t => exact (compile_correct t index).symm

private theorem concrete_output (parsed : Option Table) (values : List Nat)
    (h : parsed.map compile = some (values.map some)) (index : Nat) :
    compiledAt parsed index = values[index]? := by
  cases parsed with
  | none => simp at h
  | some t =>
    have eq : compile t = values.map some := Option.some.inj h
    change (compile t)[index]?.join = values[index]?
    rw [eq,List.getElem?_map]
    cases values[index]? <;> rfl

/-- The constructor-based source semantics of the actual Rust rank method
agrees with the existing executable Rust model. -/
theorem source_rank (r : Rank) :
    sourceAt rankTable r.val = some (RustExtracted.rankIndex r) := by
  rw [source_target,concrete_output rankTable _ rank_compiles]
  have finite : ∀ r : Rank, ([0,1,2,3,4,5,6,7,8,9] : List Nat)[r.val]? =
      some (RustExtracted.rankIndex r) := by decide
  exact finite r

theorem source_next (r : Rank) :
    sourceAt nextTable r.val = some (RustExtracted.nextRank r).val := by
  rw [source_target,concrete_output nextTable _ next_compiles]
  have finite : ∀ r : Rank, ([1,2,3,4,5,6,7,8,9,0] : List Nat)[r.val]? =
      some (RustExtracted.nextRank r).val := by decide
  exact finite r

theorem source_suit (s : Suit) :
    sourceAt suitTable s.val = some (RustExtracted.suitStrength s) := by
  rw [source_target,concrete_output suitTable _ suit_compiles]
  have finite : ∀ s : Suit, ([0,1,2,3] : List Nat)[s.val]? =
      some (RustExtracted.suitStrength s) := by decide
  exact finite s

theorem rank_rule (r : Rank) : sourceAt rankTable r.val = some r.val := by
  rw [source_rank]
  have finite : ∀ r : Rank, RustExtracted.rankIndex r = r.val := by decide
  rw [finite]

theorem manilha_rule (r : Rank) : sourceAt nextTable r.val = some (wild r).val := by
  rw [source_next]
  have finite : ∀ r : Rank, RustExtracted.nextRank r = wild r := by decide
  rw [finite]

theorem suit_rule (s : Suit) : sourceAt suitTable s.val = some s.val := by
  rw [source_suit]
  have finite : ∀ s : Suit, RustExtracted.suitStrength s = s.val := by decide
  rw [finite]

end Truco.VerifiedRules
