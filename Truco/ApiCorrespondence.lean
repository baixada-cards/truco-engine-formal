import Truco.InterfaceAudit
import Truco.ValueAudit
import Truco.ImportAudit
import Truco.HelperAudit

/-! Exact return types and the remaining public helper cases from the
match and API correspondence audit. Borrowed Rust values are snapshots of
the selected typed slot. Serializer results retain the opaque boundary. -/
namespace Truco.ApiCorrespondence
open Engine RustTransitionModel

/-- Unlike the current-player command helpers, the Match getter is optional,
not a fallible result distinguishing no hand from a completed hand. -/
def currentPlayerOption (x : RustMatchModel.State) : Option Seat :=
  x.current.bind (fun (_, c) => c.next)

theorem current_player (g : Game) (v : g.valid) :
    currentPlayerOption (RustMatchModel.encode g) = g.actor := by
  cases g with
  | waiting => rfl
  | seated h =>
    simp [currentPlayerOption,RustMatchModel.encode,Game.actor,Game.hand,
      RustTransitionEquivalence.cache_fields h v]

/-- A snapshot of either active-hand borrow, including decided hands. -/
def activeHand (x : RustMatchModel.State) : Except Error (Hand × Caches) :=
  match x.current with
  | none => .error .noHand
  | some pair => .ok pair

theorem active_hand (g : Game) : activeHand (RustMatchModel.encode g) =
    match g.hand with
    | none => .error .noHand
    | some h => .ok (h,cached h) := by cases g <;> rfl

/-- The native getter differs from active_hand in returning an Option. -/
theorem current_hand (g : Game) (v : g.valid) :
    (RustMatchModel.encode g).current = g.hand.map (fun h =>
      (h, (⟨h.actor,h.leader,!h.dealer,h.winner,champion h.score⟩ : Caches))) := by
  cases g with
  | waiting => rfl
  | seated h => simp [RustMatchModel.encode,Game.hand,RustTransitionEquivalence.cache_fields h v]

/-- Synchronization acts on the updated embedded hand, even when the old
outer caches still hold pre-action values. No embedded hand is modified. -/
theorem sync_from_active_hand (x : RustMatchModel.State) :
    RustLifecycle.synchronize x =
      match x.current with
      | none => x
      | some (h,c) => ⟨if c.handWinner.isSome then !h.dealer else x.nextDealer,
          h.score,x.current,c.matchWinner⟩ := by
  cases hx : x.current with
  | none => simp [RustLifecycle.synchronize,hx]
  | some pair =>
    rcases pair with ⟨h,c⟩
    simp [RustLifecycle.synchronize,hx,RustMatchModel.sync,RustEquivalence.other_player]

/-- The outer MatchState's next_dealer is still a byte at Rust's entry point.
The remaining fields below have the established typed representation. The
score check precedes dealer validation and the nested constructor. -/
noncomputable def fromMatchWithDealer (id : Nat) (s : SavedGame) :
    Except Error RustMatchModel.State :=
  if s.score true > 12 || s.score false > 12 ||
      (s.score true == 12 && s.score false == 12) then .error .invalidState
  else match RustLifecycle.inputSeat id with
    | none => .error .invalidState
    | some p => ImportAudit.fromMatchDirect {s with dealer := p}

theorem match_from_state (id : Nat) (s : SavedGame) :
    fromMatchWithDealer id s =
      match RustLifecycle.inputSeat id with
      | none => .error .invalidState
      | some p => (loadGame {s with dealer := p}).map RustMatchModel.encode := by
  unfold fromMatchWithDealer
  by_cases bad : (s.score true > 12 || s.score false > 12 ||
      (s.score true == 12 && s.score false == 12)) = true
  · rw [if_pos bad]
    cases e : RustLifecycle.inputSeat id with
    | none => rfl
    | some p =>
      change Except.error Error.invalidState = (loadGame {s with dealer := p}).map RustMatchModel.encode
      rw [← ImportAudit.from_match_spec]
      simp [ImportAudit.fromMatchDirect,bad]
  · rw [if_neg bad]
    cases RustLifecycle.inputSeat id with
    | none => rfl
    | some p => exact ImportAudit.from_match_spec {s with dealer := p}

/-- Direct constructor comparison includes the exact embedded cached Engine
and matches the representation chosen by the outer API constructor. -/
theorem api_from_state (s : SavedGame) :
    RustApi.fromState s = ImportAudit.fromMatchDirect s ∧
      RustApi.fromState s = (loadGame s).map RustMatchModel.encode := by
  rw [RustApi.from_state_eq,ImportAudit.from_match_spec]
  exact ⟨rfl,rfl⟩

/-- For every numeric seat the read selector handles both valid seats and the
empty slice branch. The encoding maps true to seat zero. -/
theorem hands_player (cs : Hands) (id : Nat) :
    HelperAudit.readHand cs id =
      match RustLifecycle.inputSeat id with
      | some p => cs p
      | none => [] := by
  match id with
  | 0 | 1 | _+2 => rfl

/-- The mutable score helper models the unreachable invalid-player branch
as absence of a result, and byte saturation on either valid seat as a
clamped score update. -/
theorem score_award (s : Scores) (points id : Nat) :
    HelperAudit.award s points id =
      (RustLifecycle.inputSeat id).map (fun p => replace s p (min 12 (s p + points))) := by
  match id with
  | 0 => exact (HelperAudit.score s true points).2
  | 1 => exact (HelperAudit.score s false points).2
  | _+2 => rfl

/-- All EngineError code arms, including the API-only failure absent from
Engine.Error. The Rust source witness in HelperAudit.code_source lists these
arms verbatim, while Wire.code supplies the 15 in-game codes. -/
def rustErrorCode : ValueAudit.Failure → String
  | .engine e => HelperAudit.rustCode e
  | .serialization => "SERIALIZATION_FAILED"

def contractErrorCode : ValueAudit.Failure → String
  | .engine e => Wire.code e
  | .serialization => "SERIALIZATION_FAILED"

theorem error_code (f : ValueAudit.Failure) : rustErrorCode f = contractErrorCode f := by
  cases f with
  | engine e => exact HelperAudit.code_eq e
  | serialization => rfl

private def errorArms : List (String × ValueAudit.Failure) := [
  ("InvalidInitialState", .engine .invalidState),
  ("HandAlreadyDecided", .engine .handOver),
  ("NoActiveHand", .engine .noHand),
  ("HandStillInProgress", .engine .inProgress),
  ("MatchAlreadyDecided", .engine .matchOver),
  ("ActOutOfTurn", .engine .outOfTurn),
  ("CardNotInHand", .engine .missingCard),
  ("HideNotAllowedInFirstRound", .engine .hideFirst),
  ("RaiseNotAllowed", .engine .cannotRaise),
  ("InvalidRaiseTarget", .engine .wrongTarget),
  ("NoPendingRaise", .engine .noRaise),
  ("NoPendingElevenDecision", .engine .noDecision),
  ("RaisePending", .engine .raisePending),
  ("DecisionPending", .engine .decisionPending),
  ("InvalidPlayer", .engine .invalidPlayer),
  ("SerializationFailed", .serialization)]

private def renderCodes (code : ValueAudit.Failure → String) :=
  "impl EngineError {\n    pub fn code(&self) -> &'static str {\n        match self {\n" ++
  String.join (errorArms.map (fun (variant,f) =>
    "            Self::" ++ variant ++ " => \"" ++ code f ++ "\",\n")) ++
  "        }\n    }\n}\n"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem source_codes : String.mk (HelperAudit.errorSource.toList.drop 1151) =
    renderCodes contractErrorCode := by
  rw [← funext error_code,HelperAudit.code_source]
  rfl

end Truco.ApiCorrespondence
