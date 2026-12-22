import Truco.VerifiedDispatchParser

/-! Direct operational semantics and a verified compiler for the parsed Rust
subset. Source calls resolve payload operands by the arm's shorthand binding;
the compiled route uses the action's payload directly. The independent handler
models are those already proved for the restricted Rust engine. -/
namespace Truco.VerifiedDispatch
open Engine RustTransitionModel RustResponseEquivalence

inductive Payload where
  | none
  | id (value : String)
  | to (value : Nat)
  deriving DecidableEq, Repr

def tagOf : Action → Tag
  | .card _ false => .up | .card _ true => .down
  | .raiseTo _ => .raise | .acceptRaise => .acceptRaise | .fold => .fold
  | .acceptEleven => .acceptEleven | .foldEleven => .foldEleven | .concede => .concede

def payloadOf : Action → Payload
  | .card id _ => .id id
  | .raiseTo n => .to n
  | _ => .none

/-- The only dynamic operands in the Rust call grammar are the borrowed card
id and the dereferenced numeric raise target. Parser syntax fixes the receiver,
player operand, visibility tag and dereference operator. -/
def resolveId (binder : Option String) (arg : String) (payload : Payload) : Option String :=
  if binder = some arg then match payload with | .id id => some id | _ => none
  else none

def resolveTarget (binder : Option String) (arg : String) (payload : Payload) : Option Nat :=
  if binder = some arg then match payload with | .to n => some n | _ => none
  else none

private def resume (h : Hand) (plan : Except Error (Nat × Seat)) : Except Error Hand :=
  match plan with
  | .error e => .error e
  | .ok (value, _) => match stakeOf value with
    | none => .error .invalidState
    | some k => .ok { h with phase := .play, stake := k }

private def callPlay (h : Hand) (p : Seat) (id : String) (down : Bool) : Except Error Hand :=
  (RustPlayExtracted.applyPlay h p id down).map RustPlayExtracted.Mutation.hand

private def callRaise (h : Hand) (p : Seat) (to : Nat) : Except Error Hand :=
  (RustOfferCreation.applyBody h (cached h) p to).map Prod.fst

private def callAcceptRaise (h : Hand) : Except Error Hand :=
  resume h (RustExtracted.acceptRaisePlan (pending h) h.leader h.lead)

private def callFold (h : Hand) : Except Error Hand :=
  (RustExtracted.foldRaisePlan (pending h)).map (fun award => endHand h award.1 award.2)

private def callAcceptEleven (h : Hand) : Except Error Hand :=
  resume h (RustExtracted.acceptElevenPlan (decision h) h.leader)

private def callFoldEleven (h : Hand) : Except Error Hand :=
  (RustExtracted.foldElevenPlan (decision h)).map (fun award => endHand h award.1 award.2)

private def callConcede (h : Hand) (p : Seat) : Except Error Hand :=
  let award := RustExtracted.concedePlan (pending h) h.stake.points p
  .ok (endHand h award.1 award.2)

/-- Source call evaluation resolves its variable binding and then invokes the
selected Rust helper. Invalid bindings and mismatched payload types fail. -/
def evalCall (h : Hand) (p : Seat) (payload : Payload) (binder : Option String) : Call → Except Error Hand
  | .play arg down => match resolveId binder arg payload with
    | some id => callPlay h p id down
    | none => .error .invalidState
  | .raise arg => match resolveTarget binder arg payload with
    | some to => callRaise h p to
    | none => .error .invalidState
  | .acceptRaise => callAcceptRaise h
  | .fold => callFold h
  | .acceptEleven => callAcceptEleven h
  | .foldEleven => callFoldEleven h
  | .concede => callConcede h p

inductive Route where
  | play (down : Bool) | raise
  | acceptRaise | fold | acceptEleven | foldEleven | concede
  deriving DecidableEq, Repr

/-- Compilation discharges binding-name lookup. It preserves the target
helper, player, dereference mode and visibility from the parsed call. -/
def compileCall (binder : Option String) : Call → Option Route
  | .play arg down => if binder = some arg then some (.play down) else none
  | .raise arg => if binder = some arg then some .raise else none
  | .acceptRaise => some .acceptRaise
  | .fold => some .fold
  | .acceptEleven => some .acceptEleven
  | .foldEleven => some .foldEleven
  | .concede => some .concede

/-- The compiled dispatcher passes the action payload directly, without any
source-name lookup or interpretation of a call AST. -/
def runRoute (h : Hand) (p : Seat) (payload : Payload) : Route → Except Error Hand
  | .play down => match payload with
    | .id id => callPlay h p id down
    | _ => .error .invalidState
  | .raise => match payload with
    | .to to => callRaise h p to
    | _ => .error .invalidState
  | .acceptRaise => callAcceptRaise h
  | .fold => callFold h
  | .acceptEleven => callAcceptEleven h
  | .foldEleven => callFoldEleven h
  | .concede => callConcede h p

/-- Generic compiler correctness, for arbitrary source call, payload,
visibility, variable name and hand. No concrete Rust file is assumed. -/
theorem compile_call_correct {binder : Option String} {c : Call} {r : Route}
    (compiled : compileCall binder c = some r) (h : Hand) (p : Seat) (payload : Payload) :
    evalCall h p payload binder c = runRoute h p payload r := by
  cases c with
  | play arg down =>
    by_cases same : binder = some arg <;> simp [compileCall,same] at compiled
    subst r
    cases payload <;> simp [evalCall,resolveId,same,runRoute]
  | raise arg =>
    by_cases same : binder = some arg <;> simp [compileCall,same] at compiled
    subst r
    cases payload <;> simp [evalCall,resolveTarget,same,runRoute]
  | _ => cases compiled; rfl

abbrev CompiledArm := Tag × Route

def compileArms : List Arm → Option (List CompiledArm)
  | [] => some []
  | a :: rest => do
    let route ← compileCall a.pattern.binder a.call
    let remaining ← compileArms rest
    some ((a.pattern.tag,route) :: remaining)

/-- A Rust match picks the first matching variant. The same first-match rule
is used for the compiled list; no uniqueness premise is needed for this
semantic preservation theorem. -/
def evalArms (h : Hand) (p : Seat) (a : Action) : List Arm → Except Error Hand
  | [] => .error .invalidState
  | arm :: rest =>
    if arm.pattern.tag = tagOf a then evalCall h p (payloadOf a) arm.pattern.binder arm.call
    else evalArms h p a rest

def runArms (h : Hand) (p : Seat) (a : Action) : List CompiledArm → Except Error Hand
  | [] => .error .invalidState
  | (tag,route) :: rest =>
    if tag = tagOf a then runRoute h p (payloadOf a) route
    else runArms h p a rest

/-- Generic first-match dispatch compilation theorem for every accepted list
of arms, including different arm order and alternative valid routing. -/
theorem compile_arms_correct {source : List Arm} {target : List CompiledArm}
    (compiled : compileArms source = some target) (h : Hand) (p : Seat) (a : Action) :
    evalArms h p a source = runArms h p a target := by
  induction source generalizing target with
  | nil => simp [compileArms] at compiled; subst target; rfl
  | cons arm rest ih =>
    simp only [compileArms] at compiled
    cases route : compileCall arm.pattern.binder arm.call <;> simp [route,Option.bind] at compiled
    rename_i r
    cases remaining : compileArms rest <;> simp [remaining,Option.bind] at compiled
    subst target
    by_cases matched : arm.pattern.tag = tagOf a
    · simpa [evalArms,runArms,matched] using compile_call_correct route h p (payloadOf a)
    · simpa [evalArms,runArms,matched] using ih remaining

def evalGuard (guard : Guard) (h : Hand) (p : Seat) : Except Error Unit :=
  if (cached h).handWinner.isSome then .error guard.decided
  else if (cached h).next = some p then .ok () else .error guard.inactive

structure CompiledProgram where
  guard : Guard
  arms : List CompiledArm
  deriving DecidableEq, Repr

def compileProgram (pr : Program) : Option CompiledProgram := do
  let arms ← compileArms pr.arms
  some ⟨pr.guard,arms⟩

def evalProgram (pr : Program) (h : Hand) (p : Seat) (a : Action) : Except Error Hand :=
  (evalGuard pr.guard h p).bind (fun _ => evalArms h p a pr.arms)

def runProgram (pr : CompiledProgram) (h : Hand) (p : Seat) (a : Action) : Except Error Hand :=
  (evalGuard pr.guard h p).bind (fun _ => runArms h p a pr.arms)

/-- Generic compiler correctness for every successfully compiled program.
The active-turn guard, including either parsed error constructor and its
precedence, is evaluated before any selected call. -/
theorem compile_program_correct {source : Program} {target : CompiledProgram}
    (compiled : compileProgram source = some target) (h : Hand) (p : Seat) (a : Action) :
    evalProgram source h p a = runProgram target h p a := by
  unfold compileProgram at compiled
  cases e : compileArms source.arms <;> simp [e,Option.bind] at compiled
  subst target
  unfold evalProgram runProgram
  rw [show evalArms h p a source.arms = runArms h p a (compileArms source.arms |>.getD []) from by
    simp [e,compile_arms_correct e h p a]]
  simp [e]

def actualCompiled : CompiledProgram := ⟨⟨.handOver,.outOfTurn⟩,[
  (.up,.play false),(.down,.play true),(.raise,.raise),(.acceptRaise,.acceptRaise),
  (.fold,.fold),(.acceptEleven,.acceptEleven),(.foldEleven,.foldEleven),(.concede,.concede)]⟩

theorem compiled_engine_program : compileProgram actualProgram = some actualCompiled := by decide

/-- The kernel-compiled action table agrees with the existing verified
Rust helper dispatcher for every typed action and hand. -/
theorem compiled_dispatch_eq (h : Hand) (p : Seat) (a : Action) :
    runProgram actualCompiled h p a = RustDispatch.dispatch h p a := by
  unfold runProgram RustDispatch.dispatch
  have guard : evalGuard actualCompiled.guard h p = RustDispatch.guardTurn h p := rfl
  rw [guard]
  cases e : RustDispatch.guardTurn h p with
  | error err => rfl
  | ok u =>
    cases u
    cases a with
    | card id d => cases d <;> rfl
    | _ => rfl

/-- End-to-end connection from the Rust source text included by Lean, through
source AST evaluation and verified compilation, to the existing dispatcher. -/
theorem source_dispatch (h : Hand) (p : Seat) (a : Action) :
    (parseProgram engineSource).map (fun ast => evalProgram ast h p a) =
      some (RustDispatch.dispatch h p a) := by
  rw [parsed_engine_source]
  exact congrArg some ((compile_program_correct compiled_engine_program h p a).trans (compiled_dispatch_eq h p a))

/-- The actual parsed Rust action body agrees with the Lean step operation
for every valid hand and action, including errors. -/
theorem source_step (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    (parseProgram engineSource).map (fun ast => evalProgram ast h p a) = some (h.step p a) := by
  rw [source_dispatch,RustDispatch.step_eq h p a v]

/-- A separate checkout can be checked with the same kernel parser. Any source
that parses to the verified AST has the same semantics on all valid hands.
This statement is independent of the neighboring checkout used above. -/
theorem parsed_source_step {source : String} (parsed : parseProgram source = some actualProgram)
    (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    (parseProgram source).map (fun ast => evalProgram ast h p a) = some (h.step p a) := by
  rw [parsed]
  exact congrArg some ((compile_program_correct compiled_engine_program h p a).trans
    ((compiled_dispatch_eq h p a).trans (RustDispatch.step_eq h p a v)))

end Truco.VerifiedDispatch
