import Truco.AuditContract
import Truco.RustAtomic
import Truco.ValueAudit

/-! Isolated helper comparisons and preservation of the full exported record. -/
namespace Truco.EngineCorrespondence
open Engine RustTransitionModel RustTransitionEquivalence

/-- The parsed guard alone checks terminal status before comparing the turn. -/
theorem active_turn (h : Hand) (p : Seat) :
    (VerifiedDispatch.parseProgram VerifiedDispatch.engineSource).map
      (fun pr => VerifiedDispatch.evalGuard pr.guard h p) =
    some (if h.actor = some p then .ok () else .error h.turnError) := by
  rw [VerifiedDispatch.parsed_engine_source]
  change some (RustDispatch.guardTurn h p) = _
  rw [RustDispatch.guard_eq]
  cases ph : h.phase <;> simp [ensureActive, Hand.actor, Hand.turnError, ph, next_player,
    RustEquivalence.other_player]

/-- The engine compares the numeric player argument directly with the
cached next player, before selecting a hand or calling any handler. -/
def numericGuard (h : Hand) (id : Nat) : Except Error Unit :=
  if (cached h).handWinner.isSome then .error .handOver
  else if (cached h).next.map RustAtomic.rawSeat = some id then .ok ()
  else .error .outOfTurn

/-- An invalid explicit seat cannot pass the raw cache comparison. The
terminal error still takes precedence. -/
theorem invalid_active_turn (h : Hand) (v : Valid h) (id : Nat) (bad : 1 < id) :
    numericGuard h id = .error h.turnError := by
  unfold numericGuard
  rw [cache_fields h v]
  have ne := RustAtomic.guard_rejects_invalid_player h.actor id bad
  simp only [ne, ↓reduceIte]
  cases ph : h.phase <;> simp [Hand.winner, Hand.turnError, Hand.actor, ph]

/-- The hidden-play helper is a pure query of the completed-round vector. -/
theorem hidden_allowed (h : Hand) :
    (VerifiedPlay.parseSource VerifiedDispatch.engineSource).map
      (fun _ => RustPlayExtracted.hidden h) = some (decide (h.rounds ≠ [])) := by
  rw [VerifiedPlay.parsed_engine_source]
  cases e : h.rounds <;> simp [RustPlayExtracted.hidden,e]

/-- The source filter is applied to an arbitrary input list, including lists
which are empty or contain repeated actions. -/
theorem strategic_filter (actions : List Action) :
    (if RustAtomic.filterSourceChecked then some (actions.filter RustAtomic.strategic) else none) =
      some (actions.filter (· != .concede)) := by
  rw [if_pos (by exact RustAtomic.filter_source_checked),
    funext RustAtomic.strategic_predicate]

/-- Model the separately stored hand-winner field rather than the phase's
implicit hand winner in the projected typed persistence record. -/
def rawExport (h : Hand) (c : Caches) : InterfaceAudit.RawHandFields × Option Seat × Option Seat :=
  (InterfaceAudit.rawHand h c,c.handWinner,c.matchWinner)

theorem export_state (h : Hand) (v : Valid h) :
    rawExport h (cached h) = (InterfaceAudit.handState h,h.winner,champion h.score) := by
  unfold rawExport
  rw [InterfaceAudit.hand_state h v,cache_fields h v]

private def valueBodyChecked : Bool :=
  let src := String.mk ((VerifiedDispatch.engineSource.toList.drop 8997).take 600)
  VerifiedOffer.recognizesHelper src
    "\n    pub fn public_state_value(&self) -> Result<Value, EngineError> {\n"
    (VerifiedDispatch.tokens "serde_json::to_value(self.public_state()).map_err(|_| EngineError::SerializationFailed)")

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem value_body_checked : valueBodyChecked = true := by decide

/-- Both successful serialization and serialization failure are observable,
for the same arbitrary serializer. The serializer itself remains abstract. -/
theorem public_state_value {V : Type} (serialize : RustViews.PublicHand → Option V)
    (h : Hand) (v : Valid h) :
    (if valueBodyChecked then some (ValueAudit.convert serialize (.ok (RustViews.rustPublic h (cached h)))) else none) =
      some (ValueAudit.convert serialize (.ok (RustViews.publicRecord h.publicView))) := by
  rw [if_pos (by exact value_body_checked), ValueAudit.hand_value serialize h v]

/-- At the resolve_round call site both current plays have already been
appended. The previous leader and original leader still come from the
existing history. All visible mutation fields are compared. -/
theorem resolve_round (h : Hand) (a b : Play) (play : h.phase = .play)
    (chain : consistent h.turnup.rank (!h.dealer) h.rounds = true)
    (bound : h.rounds.length < 3) :
    VerifiedPlay.sourceResolve h (ordinaryLeader h) (originalLeader h) [a,b] =
      .ok ⟨h.resolve a b,(h.resolve a b).leader,(h.resolve a b).actor,
        champion (h.resolve a b).score⟩ := by
  rw [VerifiedPlay.resolve_projection]
  unfold RustPlayExtracted.resolve Hand.resolve
  simp only [ordinaryLeader,RustEquivalence.expected_leader, RustEquivalence.compare_plays,
    originalLeader,RustEquivalence.first_leader_consistent h chain,Hand.verdict,
    List.map_append,List.map_cons,List.map_nil]
  rw [RustEquivalence.hand_winner]
  · cases w : outcome (!h.dealer) (h.rounds.map Round.winner ++ [comparePlays h.turnup.rank a b]) <;>
      simp [w,RustPlayExtracted.close,Hand.close,RustEquivalence.score_award,
        RustEquivalence.score_winner,Hand.leader, Hand.actor, Hand.cardTurn, Round.next,
        List.getLast?_append,play]
  · simp; omega

/-- For any award amount in the modeled domain the complete mutable
response record reflects the saturated score, cleared pending state and
next player, retained round state and derived match champion. -/
theorem end_hand (s : VerifiedResponse.State) (w : Seat) (points : Nat) :
    VerifiedResponse.sourceEnd s w points =
    {s with
      winner := some w
      pendingRaise := none
      pendingDecision := none
      next := none
      score := replace s.score w (min 12 (s.score w + points))
      matchWinner := champion (replace s.score w (min 12 (s.score w + points)))} := by
  rw [VerifiedResponse.end_correct]
  simp [VerifiedResponse.compiledEnd, RustEquivalence.score_award,RustEquivalence.score_winner]

private theorem numeric_guard_typed (h : Hand) (v : Valid h) (p : Seat) :
    numericGuard h (RustAtomic.rawSeat p) =
      if h.actor = some p then .ok () else .error h.turnError := by
  unfold numericGuard
  rw [cache_fields h v]
  have inj : h.actor.map RustAtomic.rawSeat = some (RustAtomic.rawSeat p) ↔ h.actor = some p := by
    cases h.actor with
    | none => simp
    | some q => cases p <;> cases q <;> decide
  simp only [inj]
  cases ph : h.phase <;> simp [Hand.winner, Hand.turnError, Hand.actor, ph]

/-- Complete numeric guard comparison, including the unsupported-seat case. -/
theorem numeric_active_turn (h : Hand) (v : Valid h) (id : Nat) :
    numericGuard h id = (match RustLifecycle.inputSeat id with
      | none => .error h.turnError
      | some p => if h.actor = some p then .ok () else .error h.turnError) := by
  match id with
  | 0 => exact numeric_guard_typed h v true
  | 1 => exact numeric_guard_typed h v false
  | n+2 => exact invalid_active_turn h v (n+2) (by omega)

/-- The explicit menu entry point uses the raw guard before accessing the
seat-indexed cards. Any unsupported seat fails at that guard. -/
def numericMenu (h : Hand) (id : Nat) : Option (Except Error (List Action)) :=
  match numericGuard h id with
  | .error e => some (.error e)
  | .ok () => (RustLifecycle.inputSeat id).bind fun p =>
    VerifiedMenu.checkedQuery VerifiedDispatch.engineSource VerifiedMenu.stateSource
      VerifiedMenu.rulesSource VerifiedOffer.librarySource h p

theorem numeric_legal_actions (h : Hand) (v : Valid h) (id : Nat) :
    numericMenu h id = some (match RustLifecycle.inputSeat id with
      | none => .error h.turnError
      | some p => h.query p) := by
  have typed (p : Seat) : numericMenu h (RustAtomic.rawSeat p) = some (h.query p) := by
    unfold numericMenu
    rw [numeric_guard_typed h v p]
    have enc : RustLifecycle.inputSeat (RustAtomic.rawSeat p) = some p := by cases p <;> rfl
    rw [enc]
    by_cases turn : h.actor = some p
    · simp only [turn,↓reduceIte,Except.ok,Option.bind]
      exact VerifiedMenu.source_query_full h p v
    · simp [turn,Hand.query]
  match id with
  | 0 => exact typed true
  | 1 => exact typed false
  | n+2 => simp [numericMenu,invalid_active_turn h v (n+2) (by omega),RustLifecycle.inputSeat]

/-- The strategic wrapper propagates the same numeric-seat guard errors and
filters only successfully constructed menus. -/
def numericStrategic (h : Hand) (id : Nat) : Option (Except Error (List Action)) :=
  if RustAtomic.filterSourceChecked then
    (numericMenu h id).map (Except.map (List.filter RustAtomic.strategic))
  else none

theorem numeric_strategic_actions (h : Hand) (v : Valid h) (id : Nat) :
    numericStrategic h id = some (match RustLifecycle.inputSeat id with
      | none => .error h.turnError
      | some p => h.query p true) := by
  unfold numericStrategic
  rw [if_pos (by exact RustAtomic.filter_source_checked),numeric_legal_actions h v id]
  cases e : RustLifecycle.inputSeat id with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    unfold Hand.query
    by_cases turn : h.actor = some p
    · simp [turn,Except.map,Hand.strategic,funext RustAtomic.strategic_predicate]
    · simp [turn,Except.map]

/-- The raw guard is also first in the action dispatcher. On successful
seat selection the complete source mutation is checked independently. -/
noncomputable def numericDispatch (h : Hand) (id : Nat) (a : Action) :
    Option (Except Error (MoveAudit.HandStores.Static × VerifiedResponse.State)) :=
  match numericGuard h id with
  | .error e => some (.error e)
  | .ok () => (RustLifecycle.inputSeat id).bind fun p => MoveAudit.HandStores.checkedDispatch h p a

theorem numeric_apply_action (h : Hand) (v : Valid h) (id : Nat) (a : Action) :
    numericDispatch h id a = some (match RustLifecycle.inputSeat id with
      | none => .error h.turnError
      | some p => (h.step p a).map MoveAudit.HandStores.expected) := by
  have typed (p : Seat) : numericDispatch h (RustAtomic.rawSeat p) a =
      some ((h.step p a).map MoveAudit.HandStores.expected) := by
    unfold numericDispatch
    rw [numeric_guard_typed h v p]
    have enc : RustLifecycle.inputSeat (RustAtomic.rawSeat p) = some p := by cases p <;> rfl
    rw [enc]
    by_cases turn : h.actor = some p
    · simp only [turn,↓reduceIte,Except.ok,Option.bind]
      exact MoveAudit.HandStores.checked_full_step h p a v
    · simp [turn,Hand.step,Hand.choices,Hand.reject,Except.map]
  match id with
  | 0 => exact typed true
  | 1 => exact typed false
  | n+2 => simp [numericDispatch,invalid_active_turn h v (n+2) (by omega),RustLifecycle.inputSeat]

end Truco.EngineCorrespondence
