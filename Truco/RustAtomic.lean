import Truco.VerifiedHandlers
import Truco.VerifiedMenu
import Truco.VerifiedAction

/-! Retain state at the site of each Rust error. A mutable method returning
an error does not imply rollback. Allocation failure, unsafe or foreign
code remain outside the typed model. -/
namespace Truco.RustAtomic
open Engine
open VerifiedResponse

/-- Option.take on None stores None (the existing field value).
On Some the option is cleared before subsequent statements. -/
def responseRun (p : Seat) : List Stmt → Frame → Frame × Except Error Unit
  | [], f => (f,.ok ())
  | stmt :: rest, f =>
    match evalStmt p f stmt with
    | .error e => (f,.error e)
    | .ok next => responseRun p rest next

def responseExec (handler : Handler) (s : State) (p : Seat) :
    State × Except Error Unit :=
  let (f,r) := responseRun p (statements handler) ⟨s,none,none⟩
  (f.state,r)

def recover {α : Type} (r : α × Except Error Unit) : Except Error α :=
  r.2.map (fun _ => r.1)

theorem response_run_result (p : Seat) (stmts : List Stmt) (f : Frame) :
    recover (responseRun p stmts f) = execute p stmts f := by
  induction stmts generalizing f with
  | nil => rfl
  | cons stmt rest ih =>
    simp only [responseRun,execute]
    cases step : evalStmt p f stmt with
    | error e => rfl
    | ok next => exact ih next

theorem response_result (handler : Handler) (s : State) (p : Seat) :
    recover (responseExec handler s p) = interpret handler s p := by
  unfold responseExec interpret
  rw [← response_run_result]
  cases responseRun p (statements handler) ⟨s,none,none⟩ with
  | mk f r => cases r <;> rfl

/-- No successful take is followed by an error that would leave the pending
field cleared. -/
theorem response_atomic (handler : Handler) (s : State) (p : Seat) (e : Error)
    (err : (responseExec handler s p).2 = .error e) :
    (responseExec handler s p).1 = s := by
  cases handler with
  | acceptRaise m v n =>
    cases q : s.pendingRaise <;> simp [responseExec,responseRun,statements,evalStmt,q] at *
  | foldRaise m v =>
    cases q : s.pendingRaise <;> simp [responseExec,responseRun,statements,evalStmt,q] at *
  | acceptEleven m v n =>
    cases q : s.pendingDecision <;> simp [responseExec,responseRun,statements,evalStmt,q] at *
  | foldEleven m v =>
    cases q : s.pendingDecision <;> simp [responseExec,responseRun,statements,evalStmt,q] at *
  | concede v => simp [responseExec,responseRun,statements,evalStmt] at err

theorem response_source_atomic (handler : Handler) (s : State) (p : Seat) (e : Error)
    (_source : matchesSource handler) (err : (responseExec handler s p).2 = .error e) :
    (responseExec handler s p).1 = s :=
  response_atomic handler s p e err

/-- Rust's position lookup justifies the index passed to Vec::remove. -/
theorem lookup_remove_index (cards : List Held) (id : String) (i : Nat)
    (found : cards.findIdx? (fun c => c.id == id) = some i) :
    i < cards.length ∧ ∃ card,
      cards[i]? = some card ∧ (cards.eraseIdx i).length = cards.length - 1 := by
  have lt := (List.findIdx?_eq_some_iff_findIdx_eq.mp found).1
  exact ⟨lt,cards[i],List.getElem?_eq_getElem lt,by simp [List.length_eraseIdx,lt]⟩

/-- A single existing lead plus an appended card yields exactly two
resolvable plays if the early one-play return is not taken. -/
theorem resolve_indices (h : Hand) (b : Play)
    (resolve : (h.lead.toList ++ [b]).length ≠ 1) :
    ∃ a, h.lead.toList ++ [b] = [a,b] := by
  cases q : h.lead with
  | none => simp [q] at resolve
  | some a => exact ⟨a,by simp [q]⟩

theorem resolve_cannot_error (h z : Hand) (b : Play)
    (resolve : (h.lead.toList ++ [b]).length ≠ 1) :
    ∃ m, VerifiedPlay.sourceResolve z (RustTransitionModel.ordinaryLeader h)
      (RustTransitionModel.originalLeader h) (h.lead.toList ++ [b]) = .ok m := by
  obtain ⟨a, eq⟩ := resolve_indices h b resolve
  rw [eq]
  simp only [VerifiedPlay.sourceResolve]
  split <;> exact ⟨_,rfl⟩

/-- Explicit error poststate at the card mutation site. The changed hand and
plays are retained even on the hypothetical invalid-vector branch after
removing a card and pushing the play. -/
def playExec (pr : VerifiedPlay.Program) (h : Hand) (p : Seat) (id : String) (down : Bool) :
    (Hand × List Play) × Except Error RustPlayExtracted.Mutation :=
  match VerifiedPlay.evalGuards h down pr.guards with
  | .error e => ((h,h.lead.toList),.error e)
  | .ok () =>
    match VerifiedPlay.sourceRemove (h.hands p) id with
    | none => ((h,h.lead.toList),.error pr.missingCard)
    | some (card,rest) =>
      let z := {h with hands := replace h.hands p rest}
      let plays := h.lead.toList ++ [⟨p,card,down⟩]
      let result := if plays.length = 1 then
        .ok (⟨{z with lead := plays.head?},RustTransitionModel.ordinaryLeader h,
          some (VerifiedPlay.evalNext p pr.next),RustExtracted.scoreWinner h.score⟩ : RustPlayExtracted.Mutation)
        else VerifiedPlay.sourceResolve z (RustTransitionModel.ordinaryLeader h)
          (RustTransitionModel.originalLeader h) plays
      match result with
      | .error e => ((z,plays),.error e)
      | .ok m => ((m.hand,m.hand.lead.toList),.ok m)

theorem play_result (pr : VerifiedPlay.Program) (h : Hand) (p : Seat) (id : String) (down : Bool) :
    (playExec pr h p id down).2 = VerifiedPlay.eval pr h p id down := by
  unfold playExec VerifiedPlay.eval
  cases guards : VerifiedPlay.evalGuards h down pr.guards <;> simp only [Except.bind,Bind.bind]
  rename_i u
  cases u
  cases looked : VerifiedPlay.sourceRemove (h.hands p) id with
  | none => rfl
  | some pair =>
    rcases pair with ⟨card,rest⟩
    cases lead : h.lead <;> simp [lead,looked,Pure.pure,Except.pure,VerifiedPlay.sourceResolve]
    rename_i a
    cases RustExtracted.winner (RustTransitionModel.originalLeader h)
      (h.rounds.map Round.winner ++ [RustExtracted.compare h.turnup.rank a ⟨p,card,down⟩]) <;> rfl

theorem play_atomic (pr : VerifiedPlay.Program) (h : Hand) (p : Seat) (id : String)
    (down : Bool) (e : Error) (err : (playExec pr h p id down).2 = .error e) :
    (playExec pr h p id down).1 = (h,h.lead.toList) := by
  unfold playExec at *
  cases guards : VerifiedPlay.evalGuards h down pr.guards <;> simp only [guards] at *
  rename_i u
  cases u
  cases looked : VerifiedPlay.sourceRemove (h.hands p) id with
  | none => simp [looked]
  | some pair =>
    rcases pair with ⟨card,rest⟩
    cases lead : h.lead <;> simp [looked,lead,VerifiedPlay.sourceResolve] at err
    rename_i a
    cases outcome : RustExtracted.winner (RustTransitionModel.originalLeader h)
      (h.rounds.map Round.winner ++ [RustExtracted.compare h.turnup.rank a ⟨p,card,down⟩]) <;> simp [outcome] at err

theorem source_play_atomic (h : Hand) (p : Seat) (id : String) (down : Bool) (e : Error)
    (err : (playExec VerifiedPlay.actualProgram h p id down).2 = .error e) :
    (VerifiedPlay.parseSource VerifiedDispatch.engineSource).map
      (fun pr => (playExec pr h p id down).1) = some (h,h.lead.toList) := by
  rw [VerifiedPlay.parsed_engine_source]
  exact congrArg some (play_atomic _ h p id down e err)

/-- Raw fields of the offer mutation, including the last-raiser and next
player caches. All other engine fields are untouched by this routine. -/
structure RaiseFields where
  pending : Option (Seat × Nat × Nat)
  last : Option Seat
  next : Option Seat

def raiseFields (h : Hand) : RaiseFields :=
  ⟨(match h.phase with | .pending o => some (o.bySeat,o.previous.points,o.target.points) | _ => none),
    h.last,(RustTransitionModel.cached h).next⟩

/-- The source syntax puts every early return before all three assignments.
The raw interpreter returns the five assignment operands after evaluating
the guards and numeric target comparison. -/
def offerExec (pr : VerifiedOffer.OfferSyntax) (h : Hand) (p : Seat) (to : Nat) :
    RaiseFields × Except Error Unit :=
  match VerifiedOffer.rawEvalOffer pr h p to with
  | .error e => (raiseFields h,.error e)
  | .ok m => (⟨some (m.bidder,m.previous,m.proposed),some m.lastRaiser,some m.nextPlayer⟩,.ok ())

theorem offer_atomic (pr : VerifiedOffer.OfferSyntax) (h : Hand) (p : Seat) (to : Nat) (e : Error)
    (err : (offerExec pr h p to).2 = .error e) :
    (offerExec pr h p to).1 = raiseFields h := by
  unfold offerExec at *
  cases eq : VerifiedOffer.rawEvalOffer pr h p to <;> simp_all

theorem source_offer_atomic (h : Hand) (p : Seat) (to : Nat) (e : Error)
    (err : (offerExec VerifiedOffer.actualOffer h p to).2 = .error e) :
    (if VerifiedOffer.recognizes VerifiedDispatch.engineSource VerifiedOffer.actualOffer
      then some (offerExec VerifiedOffer.actualOffer h p to).1 else none) =
      some (raiseFields h) := by
  rw [if_pos (by exact VerifiedOffer.checked_engine_offer)]
  exact congrArg some (offer_atomic _ h p to e err)

/-- The first branch guard of apply_action is read-only. A bad raw seat
cannot advance past it when the stored next-player is a validated seat. -/
def rawSeat (p : Seat) : Nat := if p then 0 else 1

theorem guard_rejects_invalid_player (next : Option Seat) (raw : Nat) (invalid : 1 < raw) :
    next.map rawSeat ≠ some raw := by
  cases next with
  | none => simp
  | some p => cases p <;> simp [rawSeat] <;> omega

theorem accept_raise_index (lead : Option Play) (notEmpty : lead.toList ≠ []) :
    ∃ a, lead.toList[0]? = some a := by
  cases lead <;> simp_all

/-- The seat-indexed hand selection and saturation award match the only
two seat variants in the typed representation. -/
theorem typed_seat_safe (p : Seat) : rawSeat p = 0 ∨ rawSeat p = 1 := by
  cases p <;> decide

/-- Source-checked strategic menu filter preserves order and forwards errors. -/
def strategic (a : Action) : Bool := match a with
  | .concede => false
  | _ => true

theorem strategic_predicate (a : Action) : strategic a = (a != .concede) := by
  cases a <;> rfl

def menuFragment := String.mk ((VerifiedDispatch.engineSource.toList.drop 4500).take 1400)
def filterFragment := String.mk (VerifiedDispatch.engineSource.toList.drop 16597)

def filterSourceChecked : Bool :=
  VerifiedOffer.recognizesHelper menuFragment
    "\n    pub fn strategic_legal_actions(&self, player: Player) -> Result<Vec<Action>, EngineError> {\n"
    (VerifiedDispatch.tokens "Ok(filter_strategic_actions(self.legal_actions(player)?))") &&
  (match VerifiedDispatch.seekChars
      "\nfn filter_strategic_actions(actions: Vec<Action>) -> Vec<Action> {\n".toList
      filterFragment.toList with
    | none => false
    | some rest => match VerifiedDispatch.untilChars "\n}".toList rest [] with
      | none => false
      | some body => VerifiedDispatch.lexAux body [] ==
          VerifiedDispatch.tokens "actions.into_iter().filter(Action::is_strategic).collect()")

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem filter_source_checked : filterSourceChecked = true := by decide

def sourceStrategic (h : Hand) (p : Seat) : Option (Except Error (List Action)) :=
  if filterSourceChecked then
    (VerifiedMenu.checkedQuery VerifiedDispatch.engineSource VerifiedMenu.stateSource
      VerifiedMenu.rulesSource VerifiedOffer.librarySource h p).map (Except.map (List.filter strategic))
  else none

theorem strategic_query (h : Hand) (p : Seat) (v : Valid h) :
    sourceStrategic h p = some (h.query p true) := by
  unfold sourceStrategic
  rw [if_pos (by exact filter_source_checked),VerifiedMenu.source_query_full h p v]
  unfold Hand.query
  by_cases active : h.actor = some p
  · simp [active,Except.map,Hand.strategic]
    exact congrArg (fun f => (h.legal p).filter f) (funext strategic_predicate)
  · simp [active,Except.map]

/-- In particular the separate exact witness verifies Action::is_strategic
in actions.rs (its match excludes only the concession variant). -/
theorem strategic_source_witness : VerifiedAction.source = VerifiedAction.render VerifiedAction.variants :=
  VerifiedAction.source_eq

private theorem ladder_materializes (h : Hand) (p : Seat) (to : Nat) (base : Stake)
    (m : RustOfferCreation.Mutation)
    (plan : (match RustExtracted.nextRaise base.points with
      | none => Except.error Error.cannotRaise
      | some expected => if to ≠ expected then Except.error Error.wrongTarget else
          Except.ok (⟨p,base.points,to,p,RustExtracted.otherPlayer p⟩ : RustOfferCreation.Mutation)) =
        .ok m) :
    ∃ g, RustOfferCreation.materialize h (RustTransitionModel.cached h) m = .ok g := by
  have step (k : Stake) : RustExtracted.nextRaise k.points = k.next.map Stake.points := by
    cases k <;> decide
  rw [step] at plan
  cases base <;> simp [Stake.next,Stake.points] at plan
  all_goals
    split at plan
    · subst to
      cases plan
      exact ⟨_,rfl⟩
    · contradiction

/-- A successful offer guard can only assign numeric stakes from the ladder.
The typed conversion therefore cannot manufacture an error after mutation. -/
theorem raw_offer_materializes (h : Hand) (p : Seat) (to : Nat) (live : h.winner = none)
    (m : RustOfferCreation.Mutation)
    (ok : VerifiedOffer.rawEvalOffer VerifiedOffer.actualOffer h p to = .ok m) :
    ∃ g, RustOfferCreation.materialize h (RustTransitionModel.cached h) m = .ok g := by
  rw [VerifiedOffer.raw_eval_eq _ _ _ _ live,VerifiedOffer.actual_plan_eq] at ok
  unfold RustOfferCreation.plan at ok
  cases phase : h.phase with
  | decision q => simp [phase] at ok
  | pending o =>
    by_cases special : RustExtracted.eleven h.score
    · simp [phase,special] at ok
    · by_cases available : RustTransitionModel.reRaiseAvailable h p
      · simp only [phase,special,available,↓reduceIte,Bool.not_true] at ok
        exact ladder_materializes h p to o.target m ok
      · simp [phase,special,available] at ok
  | play | done =>
    by_cases special : RustExtracted.eleven h.score
    · simp [phase,special] at ok
    · by_cases available : RustTransitionModel.raiseAvailable h p
      · simp only [phase,special,available,↓reduceIte,Bool.not_true] at ok
        exact ladder_materializes h p to h.stake m ok
      · simp [phase,special,available] at ok

/-- Independent projections of every mutated field. The failed-action
poststate must coincide with all original projections. -/
structure Poststate where
  cards : Hand × List Play
  response : State
  offer : RaiseFields

def original (h : Hand) : Poststate := ⟨(h,h.lead.toList),fields h,raiseFields h⟩

def responseAction (handler : Handler) (h : Hand) (p : Seat) :
    Poststate × Except Error Unit :=
  let (s,r) := responseExec handler (fields h) p
  ({ original h with response := s },r)

def runAction (h : Hand) (p : Seat) (a : Action) : Poststate × Except Error Unit :=
  match VerifiedDispatch.evalGuard VerifiedDispatch.actualCompiled.guard h p with
  | .error e => (original h,.error e)
  | .ok () => match a with
    | .card id down =>
      let (s,r) := playExec VerifiedPlay.actualProgram h p id down
      ({ original h with cards := s },r.map (fun _ => ()))
    | .raiseTo to =>
      let (s,r) := offerExec VerifiedOffer.actualOffer h p to
      ({ original h with offer := s },r)
    | .acceptRaise => responseAction acceptRaise h p
    | .fold => responseAction foldRaise h p
    | .acceptEleven => responseAction acceptEleven h p
    | .foldEleven => responseAction foldEleven h p
    | .concede => responseAction concede h p

private theorem response_action_atomic (handler : Handler) (h : Hand) (p : Seat) (e : Error)
    (err : (responseAction handler h p).2 = .error e) :
    (responseAction handler h p).1 = original h := by
  change (responseExec handler (fields h) p).2 = .error e at err
  have same := response_atomic handler (fields h) p e err
  unfold responseAction
  change { original h with response := (responseExec handler (fields h) p).1 } = original h
  rw [same]
  rfl

/-- Atomicity for all eight typed actions in their checked dispatcher order,
including the guard's early errors and all mutating handler branches. -/
theorem run_action_atomic (h : Hand) (p : Seat) (a : Action) (e : Error)
    (err : (runAction h p a).2 = .error e) :
    (runAction h p a).1 = original h := by
  unfold runAction at *
  cases guard : VerifiedDispatch.evalGuard VerifiedDispatch.actualCompiled.guard h p with
  | error err => rfl
  | ok u =>
    cases u
    simp only [guard] at err
    cases a with
    | card id down =>
      change ((playExec VerifiedPlay.actualProgram h p id down).2.map (fun _ => ())) = .error e at err
      cases r : (playExec VerifiedPlay.actualProgram h p id down).2 with
      | ok m => simp [r,Except.map] at err
      | error e' =>
        have same := play_atomic VerifiedPlay.actualProgram h p id down e' r
        change { original h with cards := (playExec VerifiedPlay.actualProgram h p id down).1 } = original h
        rw [same]
        rfl
    | raiseTo to =>
      change (offerExec VerifiedOffer.actualOffer h p to).2 = .error e at err
      have same := offer_atomic VerifiedOffer.actualOffer h p to e err
      change {original h with offer := (offerExec VerifiedOffer.actualOffer h p to).1} = original h
      rw [same]
      rfl
    | _ => exact response_action_atomic _ h p e err

private theorem response_action_result (handler : Handler) (h : Hand) (p : Seat) :
    (responseAction handler h p).2 = (interpret handler (fields h) p).map (fun _ => ()) := by
  rw [← response_result]
  unfold responseAction recover
  cases responseExec handler (fields h) p with
  | mk s r => cases r <;> rfl

/-- Return status of the state-retaining source handler semantics coincides
with the Lean engine for all actions, not only its successes. -/
theorem run_action_result (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    (runAction h p a).2 = (h.step p a).map (fun _ => ()) := by
  unfold runAction
  cases guard : VerifiedDispatch.evalGuard VerifiedDispatch.actualCompiled.guard h p with
  | error e =>
    rw [← RustDispatch.step_eq h p a v, ← VerifiedDispatch.compiled_dispatch_eq]
    simp [VerifiedDispatch.runProgram,guard,Except.bind,Except.map]
  | ok u =>
    cases u
    have active : h.actor = some p := by
      unfold VerifiedDispatch.evalGuard at guard
      split at guard
      · contradiction
      · split at guard
        · rename_i eq
          exact (RustTransitionEquivalence.next_player h).symm.trans eq
        · contradiction
    cases a with
    | card id down =>
      change (playExec VerifiedPlay.actualProgram h p id down).2.map (fun _ => ()) = _
      rw [play_result,VerifiedPlay.compile_correct,VerifiedPlay.actual_model]
      rw [← RustPlayEquivalence.play_step h p id down v active]
      cases RustPlayExtracted.applyPlay h p id down <;> rfl
    | raiseTo to =>
      change (offerExec VerifiedOffer.actualOffer h p to).2 = _
      have guard' : RustTransitionModel.ensureActive h p = .ok () :=
        (RustDispatch.guard_eq h p) ▸ guard
      have live : h.winner = none := by
        cases ph : h.phase <;> simp [RustTransitionModel.ensureActive,Hand.winner,ph] at *
      have status := VerifiedOffer.source_offer_step_full h p to v
      simp only [VerifiedOffer.checkedAllExecution,VerifiedOffer.checked_engine_offer,
        VerifiedOffer.checked_fresh_helper,VerifiedOffer.checked_counter_helper,
        VerifiedOffer.checked_match_target, Bool.and_self, Bool.true_and, ↓reduceIte,
        Option.some.injEq] at status
      rw [← status]
      simp only [VerifiedOffer.rawApply,guard',offerExec]
      cases raw : VerifiedOffer.rawEvalOffer VerifiedOffer.actualOffer h p to with
      | error e => rfl
      | ok m =>
        obtain ⟨g,materialized⟩ := raw_offer_materializes h p to live m raw
        simp [Except.bind,Except.map,materialized]
    | acceptRaise =>
      rw [response_action_result,accept_raise h p v active]
      cases h.step p .acceptRaise <;> rfl
    | fold =>
      rw [response_action_result,fold_raise h p v active]
      cases h.step p .fold <;> rfl
    | acceptEleven =>
      rw [response_action_result,accept_eleven h p v active]
      cases h.step p .acceptEleven <;> rfl
    | foldEleven =>
      rw [response_action_result,fold_eleven h p v active]
      cases h.step p .foldEleven <;> rfl
    | concede =>
      rw [response_action_result,concede_hand h p v active]
      cases h.step p .concede <;> rfl

theorem rejected_action_preserves_poststate (h : Hand) (p : Seat) (a : Action) (v : Valid h)
    (e : Error) (reject : h.step p a = .error e) :
    (runAction h p a).1 = original h := by
  apply run_action_atomic h p a e
  rw [run_action_result h p a v,reject]
  rfl

/-- The poststate computation runs only when the dispatcher and each
mutating source method has its kernel-checked witness. -/
noncomputable def checkedRunAction (h : Hand) (p : Seat) (a : Action) :
    Option (Poststate × Except Error Unit) :=
  open scoped Classical in
  if VerifiedDispatch.parseProgram VerifiedDispatch.engineSource = some VerifiedDispatch.actualProgram ∧
    VerifiedDispatch.compileProgram VerifiedDispatch.actualProgram = some VerifiedDispatch.actualCompiled ∧
    VerifiedPlay.parseSource VerifiedDispatch.engineSource = some VerifiedPlay.actualProgram ∧
    VerifiedOffer.recognizes VerifiedDispatch.engineSource VerifiedOffer.actualOffer = true ∧
    VerifiedOffer.recognizesHelper VerifiedDispatch.engineSource VerifiedOffer.freshHeader VerifiedOffer.freshRender = true ∧
    VerifiedOffer.recognizesHelper VerifiedDispatch.engineSource VerifiedOffer.counterHeader VerifiedOffer.counterRender = true ∧
    VerifiedOffer.matchTargetDeclaration VerifiedOffer.librarySource = true ∧
    matchesSource acceptRaise ∧ matchesSource foldRaise ∧ matchesSource acceptEleven ∧
    matchesSource foldEleven ∧ matchesSource concede ∧
    VerifiedDispatch.functionBody responseFragment endHeader = some renderEnd.toList then
    some (runAction h p a)
  else none

theorem checked_run_action (h : Hand) (p : Seat) (a : Action) :
    checkedRunAction h p a = some (runAction h p a) := by
  unfold checkedRunAction
  rw [if_pos]
  exact ⟨VerifiedDispatch.parsed_engine_source,VerifiedDispatch.compiled_engine_program,VerifiedPlay.parsed_engine_source,
    VerifiedOffer.checked_engine_offer,VerifiedOffer.checked_fresh_helper,
    VerifiedOffer.checked_counter_helper,VerifiedOffer.checked_match_target,
    accept_raise_source,fold_raise_source,accept_eleven_source,fold_eleven_source,concede_source,end_source⟩

/-- Kernel-checked atomicity statement at the actual Rust source boundary. -/
theorem source_rejected_action (h : Hand) (p : Seat) (a : Action) (v : Valid h)
    (e : Error) (reject : h.step p a = .error e) :
    checkedRunAction h p a = some (original h,.error e) := by
  rw [checked_run_action]
  have state := rejected_action_preserves_poststate h p a v e reject
  have result := run_action_result h p a v
  rw [reject] at result
  exact congrArg some (Prod.ext state result)

end Truco.RustAtomic
