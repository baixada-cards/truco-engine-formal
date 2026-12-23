import TrucoRust
import Truco.Engine

/-! Typed fragment of rustc MIR. Read-only Score projections use the two
field indices in the dump. Bool discriminants are 0/1. All moved operands
are Copy scalars. This machine excludes writes through references, allocation,
and unwinding. Execution is bounded and missing blocks return none. -/
namespace Truco.EngineMir
open Engine

inductive Value where
  | num (v : Nat)
  | pair (x y : Value)
  | opt (v : Option Nat)
  | unset
  deriving DecidableEq

def flag (b : Bool) : Value := .num (if b then 1 else 0)

inductive Constant where
  | byte (n : Nat) | boolean (b : Bool) | target | auto | initial

def Constant.text : Constant → String
  | .byte n => toString n ++ "_u8" | .boolean b => toString b
  | .target => "MATCH_TARGET" | .auto => "rules::ELEVEN_AUTO_HAND_VALUE"
  | .initial => "INITIAL_HAND_VALUE"

structure Constants where
  target : Nat
  auto : Nat
  initial : Nat

def Constant.eval (k : Constants) : Constant → Value
  | .byte n => .num n | .boolean b => flag b
  | .target => .num k.target | .auto => .num k.auto | .initial => .num k.initial

inductive Expr where
  | field (index : Nat)
  | constant (c : Constant)
  | eq (reg : Nat) (c : Constant)
  | ge (reg : Nat) (c : Constant)
  | pair (lhs rhs : Nat)
  | some (v : Nat)
  | none

def reg (n : Nat) := "_" ++ toString n
def block (n : Nat) := "bb" ++ toString n

def Expr.text : Expr → String
  | .field i => "copy ((*_1)." ++ toString i ++ ": u8)"
  | .constant c => "const " ++ c.text
  | .eq r c => "Eq(move " ++ reg r ++ ", const " ++ c.text ++ ")"
  | .ge r c => "Ge(move " ++ reg r ++ ", const " ++ c.text ++ ")"
  | .pair r s => "(move " ++ reg r ++ ", move " ++ reg s ++ ")"
  | .some n => "std::option::Option::<u8>::Some(const " ++ toString n ++ "_u8)"
  | .none => "std::option::Option::<u8>::None"

abbrev Env := Nat → Value
def project (v : Value) (i : Nat) : Value :=
  match v,i with | .pair a _,0 => a | .pair _ b,1 => b | _,_ => .unset

def compareNum (f : Nat → Nat → Bool) : Value → Value → Value
  | .num a,.num b => flag (f a b)
  | _,_ => .unset

def Expr.eval (k : Constants) (ρ : Env) : Expr → Value
  | .field i => project (ρ 1) i
  | .constant c => c.eval k
  | .eq r c => compareNum (· == ·) (ρ r) (c.eval k)
  | .ge r c => compareNum (fun a b => decide (b ≤ a)) (ρ r) (c.eval k)
  | .pair r s => .pair (ρ r) (ρ s)
  | .some n => .opt (Option.some n)
  | .none => .opt Option.none

inductive Selector where
  | copy (r : Nat) | move (r : Nat) | component (r i : Nat)

def Selector.text : Selector → String
  | .copy r => "copy " ++ reg r
  | .move r => "move " ++ reg r
  | .component r i => "copy (" ++ reg r ++ "." ++ toString i ++ ": bool)"

def Selector.eval (ρ : Env) : Selector → Value
  | .copy r | .move r => ρ r
  | .component r i => project (ρ r) i

inductive Exit where
  | ret | jump (next : Nat)
  | switch (src : Selector) (arms : List (Nat × Nat)) (fallback : Nat)
  | callBoth (dest next : Nat)

def Exit.text : Exit → String
  | .ret => "return;"
  | .jump n => "goto -> " ++ block n ++ ";"
  | .switch src arms fallback =>
    "switchInt(" ++ src.text ++ ") -> [" ++ String.join (arms.map fun (n,d) =>
      toString n ++ ": " ++ block d ++ ", ") ++ "otherwise: " ++ block fallback ++ "];"
  | .callBoth dest next => reg dest ++ " = both_players_on_eleven(copy _1) -> [return: " ++
      block next ++ ", unwind continue];"

structure Block where
  writes : List (Nat × Expr)
  exit : Exit

def Block.text (i : Nat) (b : Block) :=
  "    " ++ block i ++ ": {\n" ++ String.join (b.writes.map fun (dst,e) =>
    "        " ++ reg dst ++ " = " ++ e.text ++ ";\n") ++ "        " ++ b.exit.text ++ "\n    }\n"

structure Program where
  header : String
  blocks : List Block

def Program.text (p : Program) :=
  p.header ++ String.intercalate "\n" (p.blocks.mapIdx Block.text) ++ "}\n"

def put (ρ : Env) (r : Nat) (v : Value) : Env := fun i => if i = r then v else ρ i

def write (k : Constants) (ρ : Env) (stmt : Nat × Expr) :=
  put ρ stmt.1 (stmt.2.eval k ρ)

def select (key fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (v,d) :: rest => if key = v then d else select key fallback rest

def run (k : Constants) (p : Program) (call : Value → Option Value) :
    Nat → Nat → Env → Option Value
  | 0,_,_ => none
  | fuel+1,pc,ρ => do
    let b ← p.blocks[pc]?
    let after := b.writes.foldl (write k) ρ
    match b.exit with
    | .ret => some (after 0)
    | .jump next => run k p call fuel next after
    | .switch src arms fallback =>
      let .num key := src.eval after | none
      run k p call fuel (select key fallback arms) after
    | .callBoth dest next =>
      let v ← call (after 1)
      run k p call fuel next (put after dest v)

def constants : Constants := ⟨12,3,1⟩
def validHeader := "fn is_player(_1: u8) -> bool {\n    debug player => _1;\n    let mut _0: bool;\n    scope 1 {\n    }\n\n"
def otherHeader := "fn other_player(_1: u8) -> u8 {\n    debug player => _1;\n    let mut _0: u8;\n\n"
def elevenHeader := "fn score_triggers_eleven_hand(_1: &Score) -> bool {\n    debug score => _1;\n    let mut _0: bool;\n    let mut _2: bool;\n    let mut _3: u8;\n    let mut _4: u8;\n\n"
def bothHeader := "fn both_players_on_eleven(_1: &Score) -> bool {\n    debug score => _1;\n    let mut _0: bool;\n    let mut _2: bool;\n    let mut _3: u8;\n    let mut _4: u8;\n\n"
def startingHeader := "fn starting_hand_value(_1: &Score) -> u8 {\n    debug score => _1;\n    let mut _0: u8;\n    let mut _2: bool;\n\n"
def decisionHeader := "fn eleven_hand_decision_player(_1: &Score) -> std::option::Option<u8> {\n    debug score => _1;\n    let mut _0: std::option::Option<u8>;\n    let mut _2: (bool, bool);\n    let mut _3: bool;\n    let mut _4: u8;\n    let mut _5: bool;\n    let mut _6: u8;\n\n"
def winnerHeader := "fn score_winner(_1: &Score) -> std::option::Option<u8> {\n    debug score => _1;\n    let mut _0: std::option::Option<u8>;\n    let mut _2: bool;\n    let mut _3: u8;\n    let mut _4: bool;\n    let mut _5: u8;\n\n"

def valid : Program := ⟨validHeader,[
  ⟨[],.switch (.copy 1) [(0,2),(1,2)] 1⟩,
  ⟨[(0,.constant (.boolean false))],.jump 3⟩,
  ⟨[(0,.constant (.boolean true))],.jump 3⟩,⟨[],.ret⟩]⟩

def other : Program := ⟨otherHeader,[
  ⟨[],.switch (.copy 1) [(0,2)] 1⟩,
  ⟨[(0,.constant (.byte 0))],.jump 3⟩,
  ⟨[(0,.constant (.byte 1))],.jump 3⟩,⟨[],.ret⟩]⟩

def test : Block := ⟨[(3,.field 0),(2,.eq 3 (.byte 11))],.switch (.move 2) [(0,2)] 1⟩
def second : Block := ⟨[(4,.field 1),(0,.eq 4 (.byte 11))],.jump 3⟩
def either : Program := ⟨elevenHeader,[
  test,⟨[(0,.constant (.boolean true))],.jump 3⟩,second,⟨[],.ret⟩]⟩
def both : Program := ⟨bothHeader,[
  test,second,⟨[(0,.constant (.boolean false))],.jump 3⟩,⟨[],.ret⟩]⟩

def starting : Program := ⟨startingHeader,[
  ⟨[],.callBoth 2 1⟩,⟨[],.switch (.move 2) [(0,3)] 2⟩,
  ⟨[(0,.constant .auto)],.jump 4⟩,⟨[(0,.constant .initial)],.jump 4⟩,⟨[],.ret⟩]⟩

def decision : Program := ⟨decisionHeader,[
  ⟨[(4,.field 0),(3,.eq 4 (.byte 11)),(6,.field 1),(5,.eq 6 (.byte 11)),(2,.pair 3 5)],
    .switch (.component 2 0) [(0,3)] 2⟩,
  ⟨[(0,.none)],.jump 6⟩,
  ⟨[],.switch (.component 2 1) [(0,5)] 1⟩,
  ⟨[],.switch (.component 2 1) [(0,1)] 4⟩,
  ⟨[(0,.some 1)],.jump 6⟩,⟨[(0,.some 0)],.jump 6⟩,⟨[],.ret⟩]⟩

def winner : Program := ⟨winnerHeader,[
  ⟨[(3,.field 0),(2,.ge 3 .target)],.switch (.move 2) [(0,2)] 1⟩,
  ⟨[(0,.some 0)],.jump 5⟩,
  ⟨[(5,.field 1),(4,.ge 5 .target)],.switch (.move 4) [(0,4)] 3⟩,
  ⟨[(0,.some 1)],.jump 5⟩,⟨[(0,.none)],.jump 5⟩,⟨[],.ret⟩]⟩

def preamble (k : Constants) :=
  "const MATCH_TARGET: u8 = const " ++ toString k.target ++ "_u8;\n" ++
  "const ELEVEN_AUTO_HAND_VALUE: u8 = const " ++ toString k.auto ++ "_u8;\n" ++
  "const INITIAL_HAND_VALUE: u8 = const " ++ toString k.initial ++ "_u8;\n"

def source := include_str "../.lake/rules.mir"
def render := preamble constants ++ String.join
  ([valid,other,either,both,starting,decision,winner].map Program.text)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checked : source = render := by rfl

def invoke (p : Program) (arg : Value) :=
  let init := fun a => put (fun _ => .unset) 1 a
  run constants p (fun a => run constants both (fun _ => none) 4 0 (init a)) 6 0 (init arg)

def scores (s : Scores) := Value.pair (.num (s true)) (.num (s false))
def seat (p : Seat) : Nat := if p then 0 else 1

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
theorem valid_eq (n : Nat) :
    invoke valid (.num n) = some (flag (n == 0 || n == 1)) := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem other_eq (p : Seat) :
    invoke other (.num (seat p)) = some (.num (seat (!p))) := by cases p <;> rfl

def leftScore (s : Scores) := put (fun _ => .unset) 1 (scores s)
def bothCall (a : Value) := run constants both (fun _ => none) 4 0 (put (fun _ => .unset) 1 a)
def tests (s : Scores) :=
  put (put (leftScore s) 3 (.num (s true))) 2 (flag (s true == 11))

theorem either_eq (s : Scores) :
    invoke either (scores s) = some (flag (Engine.eleven s)) := by
  change run constants either bothCall 5
    (select (if (s true == 11) then 1 else 0) 1 [(0,2)]) (tests s) = _
  unfold Engine.eleven
  cases s true == 11 <;> rfl

theorem both_eq (s : Scores) :
    bothCall (scores s) = some (flag ((s true == 11) && (s false == 11))) := by
  change run constants both (fun _ => none) 3
    (select (if (s true == 11) then 1 else 0) 1 [(0,2)]) (tests s) = _
  cases s true == 11 <;> rfl

theorem beq_eq_decide_eq (x y : Nat) : (x == y) = decide (x = y) := by apply Bool.eq_iff_iff.mpr; simp

theorem starting_eq (s : Scores) :
    invoke starting (scores s) = some (.num (if s true = 11 ∧ s false = 11 then 3 else 1)) := by
  change ((bothCall (scores s)).bind fun v =>
    run constants starting bothCall 5 1 (put (leftScore s) 2 v)) = _
  rw [both_eq]
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp only [beq_eq_decide_eq,a,b,decide_true,decide_false, and_self, and_false, false_and,
      true_and, ↓reduceIte] <;> rfl

def switchBit (b : Bool) (f t : Nat) := select (if b then 1 else 0) t [(0,f)]
def decisionRegs (s : Scores) (p q : Bool) :=
  put (put (put (put (put (leftScore s) 4 (.num (s true))) 3 (flag p)) 6 (.num (s false)))
    5 (flag q)) 2 (.pair (flag p) (flag q))

theorem decision_eq (s : Scores) :
    invoke decision (scores s) = some (.opt ((chooser s).map seat)) := by
  change run constants decision bothCall 5 (switchBit (s true == 11) 3 2)
    (decisionRegs s (s true == 11) (s false == 11)) = _
  unfold chooser
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp only [beq_eq_decide_eq,a,b,decide_true,decide_false, ↓reduceIte] <;> rfl

def winRegs (s : Scores) (p : Bool) :=
  put (put (leftScore s) 3 (.num (s true))) 2 (flag p)

theorem winner_eq (s : Scores) :
    invoke winner (scores s) = some (.opt ((champion s).map seat)) := by
  change run constants winner bothCall 5 (switchBit (decide (12 ≤ s true)) 2 1)
    (winRegs s (decide (12 ≤ s true))) = _
  unfold champion
  by_cases a : 12 ≤ s true
  · rw [if_pos a, decide_eq_true a]; rfl
  · rw [if_neg a, decide_eq_false a]
    change run constants winner bothCall 4 (switchBit (decide (12 ≤ s false)) 4 3)
      (put (put (winRegs s false) 5 (.num (s false))) 4 (flag (decide (12 ≤ s false)))) = _
    by_cases b : 12 ≤ s false
    · rw [if_pos b,decide_eq_true b]; rfl
    · rw [if_neg b,decide_eq_false b]; rfl


theorem stake_eq (d : Seat) (s : Scores) (t : Card) (cards : Hands) :
    invoke starting (scores s) = some (.num (deal d s t cards).stake.points) := by
  rw [starting_eq]
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp [deal, a, b, Stake.points]

end Truco.EngineMir
