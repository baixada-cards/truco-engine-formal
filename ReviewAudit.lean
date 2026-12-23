import TrucoRust
import Truco.ImportAudit
import Truco.RustViews
import Truco.RustHandImport
import Truco.EngineMir
import Truco.RustLifecycleSource
import Truco.VerifiedValidator
open Truco.VerifiedValidator
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def validationText := include_str (Truco.RustInputs.root / "crates/truco-engine/src/validation.rs")
theorem score_source : String.mk ((validationText.toList.drop 14301).take 290) = render score := by rfl
theorem shared_source : String.mk ((validationText.toList.drop 14592).take 1616) = render shared := by rfl
theorem live_source : String.mk ((validationText.toList.drop 2519).take 3905) = render live := by rfl
theorem finished_source : String.mk ((validationText.toList.drop 6425).take 1420) = render finished := by rfl
theorem exported_source : String.mk ((validationText.toList.drop 612).take 629) =
    "pub(crate) fn validate_exported_normalized_state(\n    state: &GameState,\n    hand_winner: Option<Player>,\n    match_winner: Option<Player>,\n) -> Result<(), EngineError> {\n    if match_winner.is_some_and(|player| !is_player(player)) {\n        return Err(EngineError::InvalidInitialState);\n    }\n    if let Some(winner) = hand_winner {\n        validate_finished_normalized_state(state, winner, match_winner)\n    } else {\n        validate_normalized_state(state)?;\n        if score_winner(&state.score).is_some() || match_winner.is_some() {\n            return Err(EngineError::InvalidInitialState);\n        }\n        Ok(())\n    }\n}\n" := by rfl

open Truco Truco.Engine
example : RustLifecycle.reviewMatches RustLifecycle.engineSource RustLifecycle.matchSource := by decide

def winnerAllowed (w : Option Nat) : Prop :=
  ∀ n ∈ w, EngineMir.invoke EngineMir.valid (.num n) = some (.num 1)

theorem winner_allowed (w : Option Nat) :
    winnerAllowed w ↔ ∀ n ∈ w, n = 0 ∨ n = 1 := by
  unfold winnerAllowed
  apply forall_congr'
  intro n
  rw [EngineMir.valid_eq]
  by_cases b : n = 0 ∨ n = 1
  · rcases b with rfl | rfl <;> simp [EngineMir.flag]
  · simp [EngineMir.flag, b, (not_or.mp b).1, (not_or.mp b).2]

noncomputable def guarded (w : Option Nat) (board : Except Error Unit) : Except Error Unit := by
  classical
  exact if winnerAllowed w then board else .error .invalidState

theorem invalid_winner_first (n : Nat) (bad : 2 ≤ n) (board : Except Error Unit) :
    guarded (some n) board = .error .invalidState := by
  have h : ¬ winnerAllowed (some n) := by
    rw [winner_allowed]
    intro good
    specialize good n rfl
    omega
  simp [guarded, h]

theorem typed_export (h : Hand) (l : Seat) (n w : Option Seat) :
    guarded (w.map EngineMir.seat) (eval (exported h l n w)) =
      RustValidator.validateNormalized h l n w := by
  have ok : winnerAllowed (w.map EngineMir.seat) := by
    rw [winner_allowed]
    cases w with
    | none => simp
    | some p => cases p <;> simp [EngineMir.seat]
  simp [guarded, ok, validate]
#print axioms typed_export
#print axioms invalid_winner_first
example : RustHandImport.reviewMatches RustHandImport.validationSource RustLifecycle.engineSource := by decide

open Truco.RustViews.Source
example : atLayout RustLifecycle.engineSource 0 engineBodies = true := by decide
example : atLayout RustLifecycle.matchSource 0 matchBodies = true := by decide

set_option maxHeartbeats 30000000 in
example : ImportAudit.Source.reviewMatches RustHandImport.validationSource
    RustLifecycle.engineSource RustLifecycle.matchSource := by decide
