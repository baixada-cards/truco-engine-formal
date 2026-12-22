import Truco.VerifiedPlaySources
import Truco.RustPlayEquivalence

/-! Verified front end for the restricted Rust card-play mutation grammar.
The source witness covers apply_play, hidden_play_allowed, and resolve_round.
Structured error checks, the lookup failure, and the next-player operand
are parsed from the actual source; the remaining fixed mutation syntax is
checked in full. This is a typed projection: an imported current round has
zero or one play, seats are Boolean, and the cached leaders are consistent.
The extracted end_hand routine is an explicit helper boundary. -/
namespace Truco.VerifiedPlay
open Engine
open VerifiedDispatch (tokens consume engineSource)

inductive Test where
  | decision | pending | hiddenDown
  deriving DecidableEq, Repr

structure Guard where
  test : Test
  error : Error
  deriving DecidableEq, Repr

inductive NextSeat where
  | player | opponent
  deriving DecidableEq, Repr

structure Program where
  guards : List Guard
  missingCard : Error
  next : NextSeat
  deriving DecidableEq, Repr

def readError : String → Option Error
  | "DecisionPending" => some .decisionPending
  | "RaisePending" => some .raisePending
  | "HideNotAllowedInFirstRound" => some .hideFirst
  | "CardNotInHand" => some .missingCard
  | _ => none

def errorName : Error → String
  | .decisionPending => "DecisionPending"
  | .raisePending => "RaisePending"
  | .hideFirst => "HideNotAllowedInFirstRound"
  | .missingCard => "CardNotInHand"
  | _ => "<unsupported>"

def testRender : Test → List String
  | .decision => tokens "self.state.pending_decision.is_some()"
  | .pending => tokens "self.state.pending_raise.is_some()"
  | .hiddenDown => tokens "matches!(visibility, Visibility::Down) && !self.hidden_play_allowed()"

def guardPrefix (t : Test) : List String :=
  ["if"] ++ testRender t ++ tokens "{ return Err(EngineError::"

def guardEnd : List String := tokens "); }"

def renderGuard (g : Guard) : List String :=
  guardPrefix g.test ++ [errorName g.error] ++ guardEnd

def inferTest (ts : List String) : Option Test :=
  ([.decision,.pending,.hiddenDown] : List Test).find? (fun t => (consume (guardPrefix t) ts).isSome)

def parseGuard (ts : List String) : Option (Guard × List String) := do
  let test ← inferTest ts
  let after ← consume (guardPrefix test) ts
  let error ← readError (← after.head?)
  let rest ← consume guardEnd after.tail
  let g := ⟨test,error⟩
  if ts = renderGuard g ++ rest then some (g,rest) else none

def parseGuards : Nat → List String → Option (List Guard × List String)
  | 0, _ => none
  | fuel + 1, ts =>
    if ts.head? = some "if" then do
      let (g,tail) ← parseGuard ts
      let (rest,remaining) ← parseGuards fuel tail
      return (g :: rest,remaining)
    else some ([],ts)

def lookupPrefix : List String := tokens
  "let hand = player_hand_mut(&mut self.state, player); let index = hand.iter().position(|card| card.id.as_ref() == card_id).ok_or(EngineError::"

def mutationPrefix : List String := tokens
  ")?; let card = hand.remove(index); self.state.current_round.plays.push(PlayedCard { player, visibility, card, }); if self.state.current_round.plays.len() == 1 { self.state.next_player = Some("

def nextRender : NextSeat → List String
  | .player => tokens "player"
  | .opponent => tokens "other_player(player)"

def mutationTail : List String := tokens "); return Ok(()); } self.resolve_round(); Ok(())"

def render (pr : Program) : List String :=
  pr.guards.flatMap renderGuard ++ lookupPrefix ++ [errorName pr.missingCard] ++
    mutationPrefix ++ nextRender pr.next ++ mutationTail

def parsePlay (ts : List String) : Option Program := do
  let (guards,rest) ← parseGuards (ts.length + 1) ts
  let after ← consume lookupPrefix rest
  let missing ← readError (← after.head?)
  let next ← consume mutationPrefix after.tail
  let operand ← ([.player,.opponent] : List NextSeat).find? (fun p => (consume (nextRender p) next).isSome)
  let pr := ⟨guards,missing,operand⟩
  if ts = render pr then some pr else none

private theorem option_checked {α β : Type} (x : Option α) (f : α → Option β) {b : β}
    (eq : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp_all

/-- Every accepted token stream is precisely the rendered mutation program. -/
theorem parse_play_sound {ts : List String} {pr : Program} (ok : parsePlay ts = some pr) :
    ts = render pr := by
  unfold parsePlay at ok
  obtain ⟨pair,_,ok⟩ := option_checked _ _ ok
  rcases pair with ⟨guards,rest⟩
  obtain ⟨a,_,ok⟩ := option_checked _ _ ok
  obtain ⟨name,_,ok⟩ := option_checked _ _ ok
  obtain ⟨error,_,ok⟩ := option_checked _ _ ok
  obtain ⟨next,_,ok⟩ := option_checked _ _ ok
  obtain ⟨operand,_,ok⟩ := option_checked _ _ ok
  dsimp at ok
  by_cases eq : ts = render ⟨guards,error,operand⟩ <;> simp [eq] at ok
  exact ok ▸ eq

def hiddenRender : List String := tokens "!self.state.completed_rounds.is_empty()"

def resolveRender : List String := tokens
  "let plays = &self.state.current_round.plays; let winner = compare_plays(&self.state.turnup, &plays[0], &plays[1]); let leader = self.state.current_round.leader; self.state.completed_rounds.push(CompletedRound { leader, winner, plays: plays.clone(), }); self.state.current_round.plays.clear(); self.state.current_round.leader = winner.unwrap_or(leader); if let Some(hand_winner) = decide_hand_winner(&self.state.completed_rounds, self.first_round_leader) { self.end_hand(hand_winner, self.state.hand_value); return; } self.state.next_player = Some(self.state.current_round.leader);"

/-- Check the three body witnesses against their parsed token grammar. -/
def parseBodies (source : SourceLayout) : Option Program :=
  if tokens source.hidden.body = hiddenRender ∧ tokens source.resolve.body = resolveRender then
    parsePlay (tokens source.play.body)
  else none

/-- A file is admitted only if the three complete method slices match the
rendered source witnesses at one of the supported layouts. -/
def parseSource (source : String) : Option Program :=
  if supportedSource source then parseBodies actualSource else none

theorem parse_source_sound {source : String} {p : Program} (ok : parseSource source = some p) :
    supportedSource source ∧
      tokens actualSource.hidden.body = hiddenRender ∧
      tokens actualSource.resolve.body = resolveRender ∧
      tokens actualSource.play.body = render p := by
  unfold parseSource at ok
  by_cases eq : supportedSource source <;> simp [eq] at ok
  unfold parseBodies at ok
  by_cases checked : tokens actualSource.hidden.body = hiddenRender ∧ tokens actualSource.resolve.body = resolveRender <;>
    simp [checked] at ok
  exact ⟨eq,checked.1,checked.2,parse_play_sound ok⟩

def actualProgram : Program := ⟨[
  ⟨.decision,.decisionPending⟩,⟨.pending,.raisePending⟩,⟨.hiddenDown,.hideFirst⟩],
  .missingCard,.opponent⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The kernel checks the actual neighboring engine source, including the
complete round resolution body and its early end_hand return. -/
theorem parsed_engine_source : parseSource engineSource = some actualProgram := by
  unfold parseSource
  rw [if_pos engine_source]
  decide

/-! The source evaluator represents Rust's pending/decision options, retained
current plays, vector insertion, and explicit next-player assignment. -/
open RustPlayExtracted

def decisionOption (h : Hand) : Option Seat :=
  match h.phase with | .decision q => some q | _ => none

def pendingOption (h : Hand) : Option Offer :=
  match h.phase with | .pending o => some o | _ => none

def evalTest (h : Hand) (down : Bool) : Test → Bool
  | .decision => (decisionOption h).isSome
  | .pending => (pendingOption h).isSome
  | .hiddenDown => down && h.rounds.isEmpty

def evalGuards (h : Hand) (down : Bool) : List Guard → Except Error Unit
  | [] => .ok ()
  | g :: rest => if evalTest h down g.test then .error g.error else evalGuards h down rest

def evalNext (p : Seat) : NextSeat → Seat
  | .player => p
  | .opponent => RustExtracted.otherPlayer p

/-- The source's position/remove pair, including the selected physical card. -/
def sourceRemove (hand : List Held) (id : String) : Option (Held × List Held) := do
  let i ← hand.findIdx? (fun c => c.id == id)
  let selected ← hand[i]?
  return (selected,hand.eraseIdx i)

/-- Evaluate the vector operations of resolve_round at the typed cache
boundary. A successful reply supplies exactly two plays in order. -/
def sourceResolve (h : Hand) (leader first : Seat) (plays : List Play) : Except Error Mutation :=
  match plays with
  | [a,b] =>
    let winner := RustExtracted.compare h.turnup.rank a b
    let completed : Round := ⟨leader,winner,plays⟩
    let cleared := {h with rounds := h.rounds ++ [completed],lead := none}
    let currentLeader := winner.getD leader
    match RustExtracted.winner first (cleared.rounds.map Round.winner) with
    | some w => .ok (RustPlayExtracted.close cleared w h.stake.points currentLeader)
    | none => .ok ⟨cleared,currentLeader,some currentLeader,RustExtracted.scoreWinner h.score⟩
  | _ => .error .invalidState

theorem resolve_projection (h : Hand) (a b : Play) :
    sourceResolve h (RustTransitionModel.ordinaryLeader h)
      (RustTransitionModel.originalLeader h) [a,b] = .ok (RustPlayExtracted.resolve h a b) := by
  simp only [sourceResolve,RustPlayExtracted.resolve,List.map_append,List.map_cons,List.map_nil]
  cases RustExtracted.winner (RustTransitionModel.originalLeader h)
    (h.rounds.map Round.winner ++ [RustExtracted.compare h.turnup.rank a b]) <;> rfl

def eval (pr : Program) (h : Hand) (p : Seat) (id : String) (down : Bool) : Except Error Mutation := do
  evalGuards h down pr.guards
  let (card,rest) ← match sourceRemove (h.hands p) id with
    | none => .error pr.missingCard
    | some result => .ok result
  let z := { h with hands := replace h.hands p rest }
  let plays := h.lead.toList ++ [⟨p,card,down⟩]
  if plays.length = 1 then
    return ⟨{ z with lead := plays.head? },RustTransitionModel.ordinaryLeader h,
      some (evalNext p pr.next),RustExtracted.scoreWinner h.score⟩
  else sourceResolve z (RustTransitionModel.ordinaryLeader h) (RustTransitionModel.originalLeader h) plays

/-! Compilation lowers source option queries to the existing typed predicate
implementations, and vector-length tests to a match on the validated lead. -/
inductive Instruction where
  | rejectDecision (e : Error)
  | rejectPending (e : Error)
  | rejectHidden (e : Error)
  deriving DecidableEq, Repr

def compileGuard (g : Guard) : Instruction :=
  match g.test with
  | .decision => .rejectDecision g.error
  | .pending => .rejectPending g.error
  | .hiddenDown => .rejectHidden g.error

structure Code where
  guards : List Instruction
  missingCard : Error
  next : NextSeat
  deriving DecidableEq, Repr

def compile (pr : Program) : Code := ⟨pr.guards.map compileGuard,pr.missingCard,pr.next⟩

def runGuards (h : Hand) (down : Bool) : List Instruction → Except Error Unit
  | [] => .ok ()
  | .rejectDecision e :: rest => if RustPlayExtracted.isDecision h then .error e else runGuards h down rest
  | .rejectPending e :: rest => if RustPlayExtracted.isPending h then .error e else runGuards h down rest
  | .rejectHidden e :: rest => if down && !RustPlayExtracted.hidden h then .error e else runGuards h down rest

theorem compile_guards_correct (h : Hand) (down : Bool) (gs : List Guard) :
    evalGuards h down gs = runGuards h down (gs.map compileGuard) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨t,e⟩
    cases t <;> cases ph : h.phase <;>
      simp [evalGuards,runGuards,compileGuard,evalTest,decisionOption,pendingOption,
        RustPlayExtracted.isDecision,RustPlayExtracted.isPending,RustPlayExtracted.hidden,ph,ih]

def run (code : Code) (h : Hand) (p : Seat) (id : String) (down : Bool) : Except Error Mutation := do
  runGuards h down code.guards
  match RustPlayExtracted.remove (h.hands p) id with
  | none => .error code.missingCard
  | some (card,rest) =>
    let z := { h with hands := fun q => if q = p then rest else h.hands q }
    let b : Play := ⟨p,card,down⟩
    match h.lead with
    | none => .ok ⟨{ z with lead := some b },RustTransitionModel.ordinaryLeader h,
      some (evalNext p code.next),RustExtracted.scoreWinner h.score⟩
    | some a => .ok (RustPlayExtracted.resolve z a b)

/-- Universal compiler correctness on the typed representation: guard order,
lookup failure, chosen card, every cache mutation, and early termination
agree for every source program in this grammar. -/
theorem compile_correct (pr : Program) (h : Hand) (p : Seat) (id : String) (down : Bool) :
    eval pr h p id down = run (compile pr) h p id down := by
  unfold eval run
  simp only [compile,compile_guards_correct]
  cases guard : runGuards h down (pr.guards.map compileGuard) with
  | error e => rfl
  | ok u =>
    have rm : sourceRemove (h.hands p) id = RustPlayExtracted.remove (h.hands p) id := rfl
    rw [rm]
    cases selected : RustPlayExtracted.remove (h.hands p) id with
    | none => rfl
    | some pair =>
      rcases pair with ⟨c,rest⟩
      cases l : h.lead with
      | none => simp [l,Bind.bind,Except.bind,Pure.pure,Except.pure,replace]
                rfl
      | some a =>
        simp [l,Bind.bind,Except.bind,Pure.pure,Except.pure,replace]
        exact resolve_projection { h with hands := fun q => if q = p then rest else h.hands q } a ⟨p,c,down⟩

/-- The parsed candidate program compiles to the existing extracted card
mutation on all typed hands, including errors and the cache result. -/
theorem actual_model (h : Hand) (p : Seat) (id : String) (d : Bool) :
    run (compile actualProgram) h p id d = RustPlayExtracted.applyPlay h p id d := by
  unfold RustPlayExtracted.applyPlay
  by_cases first : RustPlayExtracted.isDecision h = true <;>
    by_cases second : RustPlayExtracted.isPending h = true <;>
    by_cases third : d = true ∧ RustPlayExtracted.hidden h = false <;>
      simp [run,compile,actualProgram,compileGuard,runGuards,first,second,third,
        Bind.bind,Except.bind,evalNext]
  all_goals rfl

theorem source_model (h : Hand) (p : Seat) (id : String) (d : Bool) :
    (parseSource engineSource).map (fun pr => eval pr h p id d) =
      some (RustPlayExtracted.applyPlay h p id d) := by
  rw [parsed_engine_source]
  change some (eval actualProgram h p id d) = _
  rw [compile_correct,actual_model]

theorem source_step (h : Hand) (p : Seat) (id : String) (d : Bool) (v : Valid h)
    (turn : h.actor = some p) :
    (parseSource engineSource).map (fun pr => (eval pr h p id d).map Mutation.hand) =
      some (h.step p (.card id d)) := by
  rw [parsed_engine_source]
  change some ((eval actualProgram h p id d).map Mutation.hand) = _
  rw [compile_correct,actual_model,RustPlayEquivalence.play_step h p id d v turn]

end Truco.VerifiedPlay
