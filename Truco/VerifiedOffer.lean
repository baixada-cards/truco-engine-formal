import TrucoRust
import Truco.VerifiedDispatch

/-! A checked rendering witness for the Rust offer-creation method, followed
by an operational semantics and verified compiler for its restricted control
flow. The witness includes every error constructor, availability routine,
escalation operand, and all five mutation values. It is checked against actual
engine.rs characters using the kernel parser from VerifiedDispatch. -/
namespace Truco.VerifiedOffer
open Engine RustTransitionModel

inductive RaiseError where
  | cannotRaise | wrongTarget | outOfTurn | invalidState
  deriving DecidableEq, Repr

def RaiseError.rustName : RaiseError → String
  | .cannotRaise => "RaiseNotAllowed" | .wrongTarget => "InvalidRaiseTarget"
  | .outOfTurn => "ActOutOfTurn" | .invalidState => "InvalidInitialState"

def RaiseError.value : RaiseError → Error
  | .cannotRaise => .cannotRaise | .wrongTarget => .wrongTarget
  | .outOfTurn => .outOfTurn | .invalidState => .invalidState

inductive Availability where
  | fresh | again
  deriving DecidableEq, Repr

def Availability.rustName : Availability → String
  | .fresh => "raise_available" | .again => "re_raise_available"

def Availability.eval (h : Hand) (p : Seat) : Availability → Bool
  | .fresh => raiseAvailable h p | .again => reRaiseAvailable h p

inductive PendingBase where
  | pendingTarget | currentStake
  deriving DecidableEq, Repr

def PendingBase.source : PendingBase → String
  | .pendingTarget => "pending_raise.to" | .currentStake => "self.state.hand_value"

def PendingBase.eval (h : Hand) (o : Offer) : PendingBase → Nat
  | .pendingTarget => o.target.points | .currentStake => h.stake.points

inductive SeatOperand where
  | player | opponent
  deriving DecidableEq, Repr

def SeatOperand.source : SeatOperand → String
  | .player => "player" | .opponent => "other_player(player)"

def SeatOperand.eval (p : Seat) : SeatOperand → Seat
  | .player => p | .opponent => RustExtracted.otherPlayer p

inductive AmountOperand where
  | requested | expected | base | currentStake
  deriving DecidableEq, Repr

def AmountOperand.source : AmountOperand → String
  | .requested => "to" | .expected => "expected" | .base => "escalates_from"
  | .currentStake => "self.state.hand_value"

def AmountOperand.eval (h : Hand) (to expected base : Nat) : AmountOperand → Nat
  | .requested => to | .expected => expected | .base => base | .currentStake => h.stake.points

/-- Rust shorthand `to` and explicit `to: expr` are separate syntax forms. -/
inductive TargetField where
  | shorthand | explicit (value : AmountOperand)
  deriving DecidableEq, Repr

def TargetField.source : TargetField → String
  | .shorthand => "to" | .explicit value => "to: " ++ value.source

def TargetField.eval (h : Hand) (to expected base : Nat) : TargetField → Nat
  | .shorthand => to | .explicit value => value.eval h to expected base

structure MutationSyntax where
  bidder : SeatOperand
  proposed : TargetField
  previous : AmountOperand
  last : SeatOperand
  next : SeatOperand
  deriving DecidableEq, Repr

structure OfferSyntax where
  decisionError : RaiseError
  elevenError : RaiseError
  pendingAvailability : Availability
  pendingBase : PendingBase
  ordinaryAvailability : Availability
  availableError : RaiseError
  nextError : RaiseError
  targetError : RaiseError
  mutation : MutationSyntax
  deriving DecidableEq, Repr

/-- Render every structural token of the supported Rust body. Only the
operands and error constructors represented in the AST can vary. -/
def render (pr : OfferSyntax) : List String := VerifiedDispatch.tokens (
    "if self.state.pending_decision.is_some() { return Err(EngineError::" ++ pr.decisionError.rustName ++ "); } " ++
    "if score_triggers_eleven_hand(&self.state.score) { return Err(EngineError::" ++ pr.elevenError.rustName ++ "); } " ++
    "let (available, escalates_from) = match &self.state.pending_raise { " ++
    "Some(pending_raise) => (self." ++ pr.pendingAvailability.rustName ++ "(player), " ++ pr.pendingBase.source ++ "), " ++
    "None => (self." ++ pr.ordinaryAvailability.rustName ++ "(player), self.state.hand_value), }; " ++
    "if !available { return Err(EngineError::" ++ pr.availableError.rustName ++ "); } " ++
    "let Some(expected) = next_raise_after(escalates_from) else { return Err(EngineError::" ++ pr.nextError.rustName ++ "); }; " ++
    "if to != expected { return Err(EngineError::" ++ pr.targetError.rustName ++ "); } " ++
    "self.state.pending_raise = Some(PendingRaise { raised_by: " ++ pr.mutation.bidder.source ++ ", " ++
      pr.mutation.proposed.source ++ ", previous_value: " ++ pr.mutation.previous.source ++ ", }); " ++
    "self.state.last_raised_by = Some(" ++ pr.mutation.last.source ++ "); " ++
    "self.state.next_player = Some(" ++ pr.mutation.next.source ++ "); Ok(())")

def offerHeader : String := "\n    fn apply_raise(&mut self, player: Player, to: u8) -> Result<(), EngineError> {\n"

def isLineComment : List String → Bool
  | "/" :: "/" :: _ => true
  | _ => false

/-- The body contains ordinary whole-line comments. All other lines are
retained verbatim as tokens by the restricted grammar. -/
def offerTokens (body : List Char) : List String :=
  ((VerifiedDispatch.bodyLines body).filter (!isLineComment ·)).flatten

def recognizes (source : String) (pr : OfferSyntax) : Bool :=
  match VerifiedDispatch.functionBody source offerHeader with
  | none => false
  | some body => offerTokens body == render pr

/-- Successful recognition proves that the extracted method has exactly the
rendered token grammar, independently of which syntax witness was supplied. -/
theorem recognizes_sound {source : String} {pr : OfferSyntax} (checked : recognizes source pr = true) :
    ∃ body, VerifiedDispatch.functionBody source offerHeader = some body ∧
      offerTokens body = render pr ∧
      ∃ before after, source.toList = before ++ offerHeader.toList ++ body ++ "\n    }".toList ++ after := by
  unfold recognizes at checked
  cases e : VerifiedDispatch.functionBody source offerHeader <;> simp [e] at checked
  rename_i body
  exact ⟨body,rfl,checked,VerifiedDispatch.functionBody_sound e⟩

/-- The source program's typed selection of the ordinary or pending
negotiation branch, before the availability guard. -/
def selectBase (pr : OfferSyntax) (h : Hand) (p : Seat) : Bool × Nat :=
  match h.phase with
  | .pending o => (pr.pendingAvailability.eval h p,pr.pendingBase.eval h o)
  | _ => (pr.ordinaryAvailability.eval h p,h.stake.points)

def decisionOpen (h : Hand) : Bool := match h.phase with | .decision _ => true | _ => false

/-- Direct expression evaluation of the source assignments. -/
def evalMutation (mutation : MutationSyntax) (h : Hand) (p : Seat) (to expected base : Nat) : RustOfferCreation.Mutation :=
  ⟨mutation.bidder.eval p,mutation.previous.eval h to expected base,mutation.proposed.eval h to expected base,
      mutation.last.eval p,mutation.next.eval p⟩

/-- Structured operational semantics of the rendered Rust body, with Rust's
first-error ordering and numeric mutation fields before typed decoding. -/
def evalOffer (pr : OfferSyntax) (h : Hand) (p : Seat) (to : Nat) : Except Error RustOfferCreation.Mutation :=
  if decisionOpen h then .error pr.decisionError.value
  else if RustExtracted.eleven h.score then .error pr.elevenError.value
  else
    let (available,base) := selectBase pr h p
    if !available then .error pr.availableError.value
    else match RustExtracted.nextRaise base with
      | none => .error pr.nextError.value
      | some expected =>
        if to ≠ expected then .error pr.targetError.value
        else .ok (evalMutation pr.mutation h p to expected base)

/-- Linear intermediate representation. Operands stay explicit through the
selection and assignment instructions. -/
inductive Instr where
  | rejectDecision (error : RaiseError)
  | rejectEleven (error : RaiseError)
  | chooseBase (pendingAvailability : Availability) (pendingBase : PendingBase) (ordinaryAvailability : Availability)
  | rejectUnavailable (error : RaiseError)
  | resolveTarget (error : RaiseError)
  | rejectTarget (error : RaiseError)
  | assign (mutation : MutationSyntax)
  deriving DecidableEq, Repr

structure Frame where
  available : Bool := false
  base : Nat := 0
  expected : Nat := 0
  deriving DecidableEq, Repr

def compile (pr : OfferSyntax) : List Instr := [
  .rejectDecision pr.decisionError, .rejectEleven pr.elevenError,
  .chooseBase pr.pendingAvailability pr.pendingBase pr.ordinaryAvailability,
  .rejectUnavailable pr.availableError, .resolveTarget pr.nextError,
  .rejectTarget pr.targetError, .assign pr.mutation]

/-- Interpretation of the independent instruction sequence. The frame holds
the local Rust variables `available`, `escalates_from`, and `expected`. -/
def run (h : Hand) (p : Seat) (to : Nat) : List Instr → Frame → Except Error RustOfferCreation.Mutation
  | [], _ => .error .invalidState
  | .rejectDecision err :: rest, frame =>
    if decisionOpen h then .error err.value else run h p to rest frame
  | .rejectEleven err :: rest, frame =>
    if RustExtracted.eleven h.score then .error err.value else run h p to rest frame
  | .chooseBase pendingAvailability pendingBase ordinaryAvailability :: rest, frame =>
    let pair := match h.phase with
      | .pending o => (pendingAvailability.eval h p,pendingBase.eval h o)
      | _ => (ordinaryAvailability.eval h p,h.stake.points)
    run h p to rest {frame with available := pair.1, base := pair.2}
  | .rejectUnavailable err :: rest, frame =>
    if !frame.available then .error err.value else run h p to rest frame
  | .resolveTarget err :: rest, frame =>
    match RustExtracted.nextRaise frame.base with
    | none => .error err.value
    | some expected => run h p to rest {frame with expected}
  | .rejectTarget err :: rest, frame =>
    if to ≠ frame.expected then .error err.value else run h p to rest frame
  | .assign mutation :: _, frame => .ok (evalMutation mutation h p to frame.expected frame.base)

/-- Generic compiler correctness for all admitted syntax, all typed hands,
players, numeric targets, and initial frames. Source-specific error choices,
branch operands, and final assignments are never replaced by constants. -/
theorem compile_correct (pr : OfferSyntax) (h : Hand) (p : Seat) (to : Nat) (frame : Frame) :
    run h p to (compile pr) frame = evalOffer pr h p to := by
  unfold compile evalOffer
  cases ph : h.phase <;> simp [run,selectBase,ph,decisionOpen]

/-- Reviewed syntax witness for the actual Rust offer method. -/
def actualOffer : OfferSyntax := ⟨.cannotRaise,.cannotRaise,.again,.pendingTarget,.fresh,
  .cannotRaise,.cannotRaise,.wrongTarget,⟨.player,.shorthand,.base,.player,.opponent⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The kernel checks exact token rendering against the real included Rust file. -/
theorem checked_engine_offer : recognizes VerifiedDispatch.engineSource actualOffer = true := by decide

/-- The interpreted Rust syntax equals the existing source-linked numeric
mutation plan, including error results, for every hand and numeric target. -/
theorem actual_plan_eq (h : Hand) (p : Seat) (to : Nat) :
    evalOffer actualOffer h p to = RustOfferCreation.plan h p to := by
  cases ph : h.phase <;> simp [evalOffer,actualOffer,decisionOpen,selectBase,ph,RustOfferCreation.plan,
    RaiseError.value,Availability.eval,PendingBase.eval,evalMutation,SeatOperand.eval,TargetField.eval,AmountOperand.eval] <;> rfl

/-- Source-linked execution of the numeric body, including materialization of
the pending offer, last raiser and next-player cache. -/
theorem actual_body_eq (h : Hand) (c : Caches) (p : Seat) (to : Nat) :
    (run h p to (compile actualOffer) {}).bind (RustOfferCreation.materialize h c) =
      RustOfferCreation.applyBody h c p to := by
  rw [compile_correct,actual_plan_eq]
  rfl

/-- Given a fresh kernel rendering witness for any engine checkout, the
compiled offer body, after the active-turn guard, agrees with Lean step. -/
def runActual (h : Hand) (p : Seat) (to : Nat) : Except Error Hand :=
  match ensureActive h p with
  | .error e => .error e
  | .ok () => ((run h p to (compile actualOffer) {}).bind (RustOfferCreation.materialize h (cached h))).map Prod.fst

def checkedExecution (source : String) (h : Hand) (p : Seat) (to : Nat) : Option (Except Error Hand) :=
  if recognizes source actualOffer then some (runActual h p to) else none

theorem checked_offer_step {source : String} (checked : recognizes source actualOffer = true)
    (h : Hand) (p : Seat) (to : Nat) (v : Valid h) :
    checkedExecution source h p to = some (h.step p (.raiseTo to)) := by
  simp only [checkedExecution,checked,↓reduceIte,Option.some.injEq]
  have runEq : runActual h p to = RustOfferCreation.apply h p to := by
    unfold runActual RustOfferCreation.apply
    rw [actual_body_eq]
    rfl
  exact runEq.trans (RustOfferCreation.apply_eq h p to v)

theorem source_offer_step (h : Hand) (p : Seat) (to : Nat) (v : Valid h) :
    checkedExecution VerifiedDispatch.engineSource h p to = some (h.step p (.raiseTo to)) :=
  checked_offer_step checked_engine_offer h p to v

/-! The two availability helpers used by offer creation are separately
bound to their actual Rust bodies. Their source semantics read the two phase
flags explicitly; no active-turn assumption is needed for the pending
predicate, while the fresh predicate coincides with the engine model on a
live hand. The enclosing guard proves that premise before offer execution. -/

def freshHeader : String := "\n    fn raise_available(&self, player: Player) -> bool {\n"
def counterHeader : String := "\n    fn re_raise_available(&self, player: Player) -> bool {\n"

def freshRender : List String := VerifiedDispatch.tokens
  "self.state.pending_raise.is_none() && self.state.pending_decision.is_none() && self.state.hand_value < MATCH_TARGET && !score_triggers_eleven_hand(&self.state.score) && self.state.last_raised_by != Some(player)"

def counterRender : List String := VerifiedDispatch.tokens
  "self.state.pending_raise.as_ref().is_some_and(|pending_raise| { next_raise_after(pending_raise.to).is_some() && pending_raise.raised_by != player && self.state.last_raised_by != Some(player) })"

def recognizesHelper (source header : String) (rendered : List String) : Bool :=
  match VerifiedDispatch.functionBody source header with
  | none => false
  | some body => offerTokens body == rendered

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked_fresh_helper : recognizesHelper VerifiedDispatch.engineSource freshHeader freshRender = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked_counter_helper : recognizesHelper VerifiedDispatch.engineSource counterHeader counterRender = true := by decide

/-- Rust `MATCH_TARGET` is also checked directly at the declaration. -/
def librarySource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/lib.rs")

def matchTargetDeclaration (source : String) : Bool :=
  (VerifiedDispatch.bodyLines source.toList).any (· == VerifiedDispatch.tokens "pub const MATCH_TARGET: u8 = 12;")

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked_match_target : matchTargetDeclaration librarySource = true := by decide

def pendingOpen (h : Hand) : Bool := match h.phase with | .pending _ => true | _ => false

def rawFreshAvailable (h : Hand) (p : Seat) : Bool :=
  !pendingOpen h && !decisionOpen h && h.stake.points < 12 &&
    !RustExtracted.eleven h.score && h.last != some p

def rawCounterAvailable (h : Hand) (p : Seat) : Bool :=
  match h.phase with
  | .pending o => (RustExtracted.nextRaise o.target.points).isSome && o.bySeat != p && h.last != some p
  | _ => false

theorem raw_fresh_eq (h : Hand) (p : Seat) (live : h.winner = none) :
    rawFreshAvailable h p = raiseAvailable h p := by
  cases ph : h.phase <;> simp [rawFreshAvailable,pendingOpen,decisionOpen,raiseAvailable,Hand.winner,ph] at *

theorem raw_counter_eq (h : Hand) (p : Seat) : rawCounterAvailable h p = reRaiseAvailable h p := rfl

def rawAvailability (h : Hand) (p : Seat) : Availability → Bool
  | .fresh => rawFreshAvailable h p | .again => rawCounterAvailable h p

def rawSelectBase (pr : OfferSyntax) (h : Hand) (p : Seat) : Bool × Nat :=
  match h.phase with
  | .pending o => (rawAvailability h p pr.pendingAvailability,pr.pendingBase.eval h o)
  | _ => (rawAvailability h p pr.ordinaryAvailability,h.stake.points)

private theorem raw_availability_eq (h : Hand) (p : Seat) (a : Availability) (live : h.winner = none) :
    rawAvailability h p a = a.eval h p := by cases a <;> simp [rawAvailability,Availability.eval,raw_fresh_eq h p live,raw_counter_eq]

private theorem raw_select_eq (pr : OfferSyntax) (h : Hand) (p : Seat) (live : h.winner = none) :
    rawSelectBase pr h p = selectBase pr h p := by
  unfold rawSelectBase selectBase
  cases h.phase <;> simp [raw_availability_eq h p _ live]

/-- Source evaluation through explicitly interpreted, source-bound availability
predicates. In a live hand it is exactly the previously compiled model. -/
def rawEvalOffer (pr : OfferSyntax) (h : Hand) (p : Seat) (to : Nat) : Except Error RustOfferCreation.Mutation :=
  if decisionOpen h then .error pr.decisionError.value
  else if RustExtracted.eleven h.score then .error pr.elevenError.value
  else
    let (available,base) := rawSelectBase pr h p
    if !available then .error pr.availableError.value
    else match RustExtracted.nextRaise base with
      | none => .error pr.nextError.value
      | some expected =>
        if to ≠ expected then .error pr.targetError.value
        else .ok (evalMutation pr.mutation h p to expected base)

theorem raw_eval_eq (pr : OfferSyntax) (h : Hand) (p : Seat) (to : Nat) (live : h.winner = none) :
    rawEvalOffer pr h p to = evalOffer pr h p to := by
  unfold rawEvalOffer evalOffer
  rw [raw_select_eq pr h p live]

/-- Independently evaluated source body, including the two availability
helper implementations, with the enclosing active-turn guard. -/
def rawApply (h : Hand) (p : Seat) (to : Nat) : Except Error Hand :=
  match ensureActive h p with
  | .error e => .error e
  | .ok () => ((rawEvalOffer actualOffer h p to).bind (RustOfferCreation.materialize h (cached h))).map Prod.fst

theorem raw_apply_eq (h : Hand) (p : Seat) (to : Nat) : rawApply h p to = runActual h p to := by
  unfold rawApply runActual
  cases e : ensureActive h p with
  | error err => rfl
  | ok u =>
    have live : h.winner = none := by
      cases ph : h.phase <;> simp [ensureActive,Hand.winner,ph] at *
    cases u
    rw [raw_eval_eq actualOffer h p to live,← compile_correct actualOffer h p to {}]

def checkedAllExecution (source lib : String) (h : Hand) (p : Seat) (to : Nat) : Option (Except Error Hand) :=
  if recognizes source actualOffer && recognizesHelper source freshHeader freshRender &&
      recognizesHelper source counterHeader counterRender && matchTargetDeclaration lib
  then some (rawApply h p to) else none

/-- Fresh checked rendering witnesses for all three methods and the match
constant establish the action transition for any selected source checkout. -/
theorem checked_all_step {source lib : String}
    (offerChecked : recognizes source actualOffer = true)
    (freshChecked : recognizesHelper source freshHeader freshRender = true)
    (counterChecked : recognizesHelper source counterHeader counterRender = true)
    (targetChecked : matchTargetDeclaration lib = true)
    (h : Hand) (p : Seat) (to : Nat) (v : Valid h) :
    checkedAllExecution source lib h p to = some (h.step p (.raiseTo to)) := by
  have e := checked_offer_step offerChecked h p to v
  simp [checkedExecution,offerChecked] at e
  simp [checkedAllExecution,offerChecked,freshChecked,counterChecked,targetChecked,raw_apply_eq,e]

theorem source_offer_step_full (h : Hand) (p : Seat) (to : Nat) (v : Valid h) :
    checkedAllExecution VerifiedDispatch.engineSource librarySource h p to = some (h.step p (.raiseTo to)) :=
  checked_all_step checked_engine_offer checked_fresh_helper checked_counter_helper checked_match_target h p to v

end Truco.VerifiedOffer
