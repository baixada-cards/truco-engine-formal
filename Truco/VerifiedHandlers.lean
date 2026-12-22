import Truco.VerifiedOffer
import Truco.VerifiedPlay
import Truco.VerifiedResponseEquivalence
import Truco.VerifiedDispatch

/-! Re-run the parsed dispatcher with the separate source interpreters.
All handlers expose at least the response projection. Play and offer also
have separate theorems about the full hand. -/
namespace Truco.VerifiedHandlers
open Engine VerifiedDispatch VerifiedResponse

abbrev Result := Option (Except Error State)

noncomputable def response (handler : Handler) (h : Hand) (p : Seat) : Result :=
  open scoped Classical in
  if matchesSource handler then some (interpret handler (fields h) p) else none

noncomputable def route (h : Hand) (p : Seat) (payload : Payload) : Route → Result
  | .play down => match payload with
    | .id id => ((VerifiedPlay.parseSource engineSource).map fun pr =>
        (VerifiedPlay.eval pr h p id down).map RustPlayExtracted.Mutation.hand).map (Except.map fields)
    | _ => none
  | .raise => match payload with
    | .to n => (VerifiedOffer.checkedAllExecution engineSource VerifiedOffer.librarySource h p n).map
        (Except.map fields)
    | _ => none
  | .acceptRaise => response acceptRaise h p
  | .fold => response foldRaise h p
  | .acceptEleven => response acceptEleven h p
  | .foldEleven => response foldEleven h p
  | .concede => response concede h p

noncomputable def arms (h : Hand) (p : Seat) (a : Action) : List CompiledArm → Result
  | [] => none
  | (t,r) :: rest => if t = tagOf a then route h p (payloadOf a) r else arms h p a rest

theorem active (h : Hand) (p : Seat) (a : Action) (v : Valid h) (turn : h.actor = some p) :
    arms h p a actualCompiled.arms = some ((h.step p a).map fields) := by
  cases a <;> simp only [arms, actualCompiled, tagOf, payloadOf, route, reduceCtorEq, ↓reduceIte]
  case card id down =>
    have e := congrArg (Option.map (Except.map fields)) (VerifiedPlay.source_step h p id down v turn)
    cases down <;> simp only [arms, actualCompiled, tagOf, payloadOf, route, reduceCtorEq, ↓reduceIte] <;> exact e
  case raiseTo n =>
    exact congrArg (Option.map (Except.map fields))
      (VerifiedOffer.source_offer_step_full h p n v)
  case acceptRaise =>
    change response acceptRaise h p = _
    rw [response, if_pos accept_raise_source, accept_raise h p v turn]
  case fold =>
    change response foldRaise h p = _
    rw [response, if_pos fold_raise_source, fold_raise h p v turn]
  case acceptEleven =>
    change response acceptEleven h p = _
    rw [response, if_pos accept_eleven_source, accept_eleven h p v turn]
  case foldEleven =>
    change response foldEleven h p = _
    rw [response, if_pos fold_eleven_source, fold_eleven h p v turn]
  case concede =>
    change response concede h p = _
    rw [response, if_pos concede_source, concede_hand h p v turn]

noncomputable def run (h : Hand) (p : Seat) (a : Action) : Result := do
  let program ← parseProgram engineSource
  let code ← compileProgram program
  match evalGuard code.guard h p with
  | .error e => some (.error e)
  | .ok _ => arms h p a code.arms

theorem step (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    run h p a = some ((h.step p a).map fields) := by
  unfold run
  rw [parsed_engine_source]
  simp only [Bind.bind, Option.bind, compiled_engine_program]
  cases guard : evalGuard actualCompiled.guard h p with
  | ok u =>
    apply active h p a v
    unfold evalGuard at guard
    split at guard
    · contradiction
    · split at guard
      · rename_i eq
        exact (RustTransitionEquivalence.next_player h).symm.trans eq
      · contradiction
  | error e =>
    rw [← RustDispatch.step_eq h p a v, ← compiled_dispatch_eq]
    simp [runProgram, guard, Except.bind, Except.map]

end Truco.VerifiedHandlers
