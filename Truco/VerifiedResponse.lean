import Truco.VerifiedDispatchParser
import Truco.RustResponseEquivalence

/-! Restricted response-handler syntax and semantics. A source program executes
individual Rust field mutations and the two `Option::take` operations through
local bindings. Compilation fuses those operations to a direct state update.
Both interpret the typed hand projection; arbitrary Rust memory, panic and
borrow behavior remain outside this model. -/
namespace Truco.VerifiedResponse
open Engine

structure State where
  pendingRaise : Option Offer
  pendingDecision : Option Seat
  value : Nat
  leader : Seat
  lead : Option Play
  next : Option Seat
  winner : Option Seat
  score : Scores
  matchWinner : Option Seat

inductive OfferValue where
  | previous | target
  deriving DecidableEq, Repr

def OfferValue.read (v : OfferValue) (o : Offer) : Nat :=
  match v with | .previous => o.previous.points | .target => o.target.points

def OfferValue.field : OfferValue → String
  | .previous => "previous_value"
  | .target => "to"

inductive Constant where
  | auto | fold
  deriving DecidableEq, Repr

def Constant.value : Constant → Nat | .auto => 3 | .fold => 1

def Constant.name : Constant → String
  | .auto => "ELEVEN_AUTO_HAND_VALUE"
  | .fold => "ELEVEN_FOLD_AWARD"

inductive Next where
  | normal | leader
  deriving DecidableEq, Repr

def Next.read (n : Next) (s : State) : Seat :=
  match n with
  | .leader => s.leader
  | .normal => match s.lead with
    | none => s.leader
    | some a => RustExtracted.otherPlayer a.player

inductive Missing where
  | raise | eleven
  deriving DecidableEq, Repr

def Missing.error : Missing → Error | .raise => .noRaise | .eleven => .noDecision

def Missing.name : Missing → String
  | .raise => "NoPendingRaise"
  | .eleven => "NoPendingElevenDecision"

/-- The accepted handler shapes retain the mutable field's source operand,
next-seat expression and error name as syntax. -/
inductive Handler where
  | acceptRaise (missing : Missing) (value : OfferValue) (next : Next)
  | foldRaise (missing : Missing) (value : OfferValue)
  | acceptEleven (missing : Missing) (value : Constant) (next : Next)
  | foldEleven (missing : Missing) (award : Constant)
  | concede (value : OfferValue)
  deriving DecidableEq, Repr

inductive EndStmt where
  | winner | clearRaise | clearDecision | clearNext | award | matchWinner
  deriving DecidableEq, Repr

def endStatements : List EndStmt :=
  [.winner,.clearRaise,.clearDecision,.clearNext,.award,.matchWinner]

def evalEndStmt (w : Seat) (points : Nat) (s : State) : EndStmt → State
  | .winner => { s with winner := some w }
  | .clearRaise => { s with pendingRaise := none }
  | .clearDecision => { s with pendingDecision := none }
  | .clearNext => { s with next := none }
  | .award => { s with score := RustExtracted.awardScore s.score w points }
  | .matchWinner => { s with matchWinner := RustExtracted.scoreWinner s.score }

def sourceEnd (s : State) (w : Seat) (points : Nat) : State :=
  endStatements.foldl (evalEndStmt w points) s

def compiledEnd (s : State) (w : Seat) (points : Nat) : State :=
  let score := RustExtracted.awardScore s.score w points
  { s with
    winner := some w
    pendingRaise := none
    pendingDecision := none
    next := none
    score := score
    matchWinner := RustExtracted.scoreWinner score }

theorem end_correct (s : State) (w : Seat) (points : Nat) :
    sourceEnd s w points = compiledEnd s w points := rfl

inductive Stmt where
  | takeRaise (e : Missing)
  | takeDecision (e : Missing)
  | setOfferValue (v : OfferValue)
  | setConstant (c : Constant)
  | setNext (n : Next)
  | endRaise (v : OfferValue)
  | endDecision (award : Constant)
  | endConcede (v : OfferValue)
  deriving DecidableEq, Repr

structure Frame where
  state : State
  offer : Option Offer := none
  decision : Option Seat := none

def statements : Handler → List Stmt
  | .acceptRaise e v n => [.takeRaise e,.setOfferValue v,.setNext n]
  | .foldRaise e v => [.takeRaise e,.endRaise v]
  | .acceptEleven e v n => [.takeDecision e,.setConstant v,.setNext n]
  | .foldEleven e v => [.takeDecision e,.endDecision v]
  | .concede v => [.endConcede v]

/-- One source mutation, including the local result of `Option.take`. -/
def evalStmt (p : Seat) (f : Frame) : Stmt → Except Error Frame
  | .takeRaise e => match f.state.pendingRaise with
    | none => .error e.error
    | some o => .ok { f with offer := some o, state := { f.state with pendingRaise := none } }
  | .takeDecision e => match f.state.pendingDecision with
    | none => .error e.error
    | some q => .ok { f with decision := some q, state := { f.state with pendingDecision := none } }
  | .setOfferValue value => match f.offer with
    | none => .error .invalidState
    | some o => .ok { f with state := { f.state with value := value.read o } }
  | .setConstant c => .ok { f with state := { f.state with value := c.value } }
  | .setNext n => .ok { f with state := { f.state with next := some (n.read f.state) } }
  | .endRaise value => match f.offer with
    | none => .error .invalidState
    | some o => .ok { f with state := sourceEnd f.state o.bySeat (value.read o) }
  | .endDecision value => match f.decision with
    | none => .error .invalidState
    | some q => .ok { f with state := sourceEnd f.state (RustExtracted.otherPlayer q) value.value }
  | .endConcede value =>
    let award := (f.state.pendingRaise.map value.read).getD f.state.value
    .ok { f with state := sourceEnd f.state (RustExtracted.otherPlayer p) award }

def execute (p : Seat) : List Stmt → Frame → Except Error Frame
  | [], f => .ok f
  | cmd :: rest, f => (evalStmt p f cmd).bind (execute p rest)

def interpret (handler : Handler) (s : State) (p : Seat) : Except Error State :=
  (execute p (statements handler) ⟨s,none,none⟩).map Frame.state

/-- Compiler lowering the source command sequence to direct operations. -/
def compile (handler : Handler) (s : State) (p : Seat) : Except Error State :=
  match handler with
  | .acceptRaise e v n => match s.pendingRaise with
    | none => .error e.error
    | some o => .ok { s with pendingRaise := none, value := v.read o, next := some (n.read s) }
  | .foldRaise e v => match s.pendingRaise with
    | none => .error e.error
    | some o => .ok (compiledEnd s o.bySeat (v.read o))
  | .acceptEleven e v n => match s.pendingDecision with
    | none => .error e.error
    | some _ => .ok { s with pendingDecision := none, value := v.value, next := some (n.read s) }
  | .foldEleven e v => match s.pendingDecision with
    | none => .error e.error
    | some q => .ok (compiledEnd s (RustExtracted.otherPlayer q) v.value)
  | .concede v => .ok (compiledEnd s (RustExtracted.otherPlayer p) ((s.pendingRaise.map v.read).getD s.value))

/-- Correctness of the fused compiler for every syntactically supported
handler, state, actor, error name and configurable operand. -/
theorem compile_correct (handler : Handler) (s : State) (p : Seat) :
    compile handler s p = interpret handler s p := by
  cases handler with
  | acceptRaise e v n => cases n <;> cases q : s.pendingRaise <;> simp [compile,interpret,execute,statements,evalStmt,Except.bind,Except.map,q,Next.read]
  | foldRaise e v => cases q : s.pendingRaise <;> simp [compile,interpret,execute,statements,evalStmt,Except.bind,Except.map,q,sourceEnd,endStatements,evalEndStmt,compiledEnd]
  | acceptEleven e v n => cases n <;> cases q : s.pendingDecision <;> simp [compile,interpret,execute,statements,evalStmt,Except.bind,Except.map,q,Next.read]
  | foldEleven e v => cases q : s.pendingDecision <;> simp [compile,interpret,execute,statements,evalStmt,Except.bind,Except.map,q,sourceEnd,endStatements,evalEndStmt,compiledEnd]
  | concede v => rfl

end Truco.VerifiedResponse
