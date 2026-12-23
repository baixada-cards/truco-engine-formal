import TrucoRust
import Truco.RustLifecycleSource

/-! Public live-state constructor and validator. A typed hand has valid seat
and phase encodings. The live import surface supplies no winner, so it is
represented by a hand whose phase has no winner. The next player and current
leader are explicit, including invalid combinations. -/
namespace Truco.RustHandImport
open Engine RustTransitionModel RustEquivalence RustTransitionEquivalence

/-- The review engine's public validator clones and normalizes its input. -/
noncomputable def validateState (h : Hand) (l : Seat) (n : Option Seat) : Except Error Unit :=
  (RustExtracted.normalizeTyped h).bind fun normalized =>
    RustValidator.validateNormalized normalized l n none

/-- The engine stores both winner caches as empty and derives its original
leader from the normalized completed-round history. -/
noncomputable def fromState (h : Hand) (l : Seat) (n : Option Seat) : Except Error (Hand × Caches) :=
  (RustExtracted.normalizeTyped h).bind fun normalized =>
    (RustValidator.validateNormalized normalized l n none).map fun _ =>
      (normalized, ⟨n,l,RustExtracted.firstLeader normalized.dealer normalized.rounds,none,none⟩)

private theorem map_validate (h : Hand) (l : Seat) (n : Option Seat) :
    validateState h l n = (RustMatch.fromExport ⟨h,l,n,none⟩).map (fun _ => ()) := by
  unfold validateState RustMatch.fromExport
  cases RustExtracted.normalizeTyped h with
  | error => rfl
  | ok normalized =>
    simp only [Except.bind]
    cases RustValidator.validateNormalized normalized l n none with
    | error => rfl
    | ok u => cases u; rfl

theorem validate_state_eq (h : Hand) (l : Seat) (n : Option Seat) :
    validateState h l n = (restore ⟨h,l,n,none⟩).map (fun _ => ()) := by
  rw [map_validate,RustMatch.from_export]

private theorem normalized_live {h g : Hand} (l : Seat) (n : Option Seat)
    (live : h.winner = none) (ok : restore ⟨h,l,n,none⟩ = .ok g) :
    g.winner = none := by
  have eq := (restored.mp ok).1
  rw [eq]
  cases ph : h.phase <;> simp [Hand.normalize,Hand.winner,ph] at live ⊢

theorem from_state_eq (h : Hand) (l : Seat) (n : Option Seat) (live : h.winner = none) :
    fromState h l n =
      (restore ⟨h,l,n,none⟩).map (fun g => (g,cached g)) := by
  have eq : fromState h l n = (RustMatch.fromExport ⟨h,l,n,none⟩).map
      (fun g => (g, Caches.mk n l (RustExtracted.firstLeader g.dealer g.rounds) none none)) := by
    unfold fromState RustMatch.fromExport
    cases RustExtracted.normalizeTyped h with
    | error => rfl
    | ok normalized =>
      simp only [Except.bind]
      cases RustValidator.validateNormalized normalized l n none <;> rfl
  rw [eq,RustMatch.from_export]
  cases ok : restore ⟨h,l,n,none⟩ with
  | error => rfl
  | ok g =>
    have info := restored.mp ok
    have nw := normalized_live l n live ok
    have win := info.2.2.2.2.1
    have leader := info.2.2.1
    have next : n = g.actor := info.2.2.2.1
    change l = g.leader at leader
    simp [Except.map,cache_fields g info.2.1,nw,← win,leader,next,
      first_leader_consistent g info.2.1.board.chain]

theorem accepted_replay {h g : Hand} {l : Seat} {n : Option Seat} {c : Caches}
    (live : h.winner = none) (ok : fromState h l n = .ok (g,c)) :
    c = cached g ∧ ∃ actual rs, Dealt actual ∧ Fills g.rounds rs ∧
      restore actual.save = .ok {g with rounds := rs} := by
  rw [from_state_eq h l n live] at ok
  cases r : restore ⟨h,l,n,none⟩ with
  | error => simp [Except.map,r] at ok
  | ok y =>
    simp [Except.map,r] at ok
    obtain ⟨hg,hc⟩ := ok
    subst y
    exact ⟨hc.symm,accepted_hand_replay r⟩

/-- An accepted live input can be reproduced by the same successful command
sequence in both lifecycle models, with only the documented filling of
omitted completed pairs permitted. -/
theorem accepted_command_replay {h g : Hand} {l : Seat} {n : Option Seat} {c : Caches}
    (live : h.winner = none) (ok : fromState h l n = .ok (g,c)) :
    ∃ d s commands actual, newGame d s = .ok (.waiting d s) ∧
      Engine.replay (.waiting d s) commands = .ok actual ∧
      RustLifecycle.executeAll (RustMatchModel.encode (.waiting d s)) commands =
        .ok (RustMatchModel.encode actual) ∧ Reproduces actual (.seated g) := by
  rw [from_state_eq h l n live] at ok
  cases r : restore ⟨h,l,n,none⟩ with
  | error => simp [Except.map,r] at ok
  | ok y =>
    simp [Except.map,r] at ok
    obtain ⟨hg,hc⟩ := ok
    subst y
    have info := restored.mp r
    have win : champion g.score = none := info.2.2.2.2.1.symm
    have liveG := normalized_live l n live r
    have loaded : loadGame ⟨g.dealer,g.score,none,some ⟨h,l,n,none⟩⟩ = .ok (.seated g) := by
      simp [loadGame, valid_scores info.2.1,win,r,Game.dealer,Game.score,liveG,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
    obtain ⟨d,s,commands,actual,init,run,rel⟩ := accepted_snapshot_replay loaded
    have valid : (Game.waiting d s).valid := by
      simp [newGame,Bind.bind,Except.bind,Pure.pure,Except.pure,
        throw,throwThe,MonadExceptOf.throw] at init
      exact init
    exact ⟨d,s,commands,actual,init,run,by rw [RustLifecycle.execute_all_eq _ _ valid,run]; rfl,rel⟩

/-- Exact source witness for the public wrapper. The two revisions differ
in whether normalization returns a Result. -/
def validationSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/validation.rs")

def sourceSlice (source : String) (offset : Nat) (expected : String) : Prop :=
  ((source.toList.drop offset).take expected.toList.length) = expected.toList

instance (s : String) (i : Nat) (e : String) : Decidable (sourceSlice s i e) := by
  unfold sourceSlice
  infer_instance


def reviewValidateSource (source : String) : Prop :=
  sourceSlice source 452 "pub fn validate_state(state: &GameState) -> Result<(), EngineError> {\n    let state = normalize_state(state.clone())?;\n    validate_normalized_state(&state)\n}"

instance (s : String) : Decidable (reviewValidateSource s) := by
  unfold reviewValidateSource
  infer_instance

def baselineValidateSource (source : String) : Prop :=
  sourceSlice source 415 "pub fn validate_state(state: &GameState) -> Result<(), EngineError> {\n    let state = normalize_state(state.clone());\n    validate_normalized_state(&state)\n}"

instance (s : String) : Decidable (baselineValidateSource s) := by
  unfold baselineValidateSource
  infer_instance

def reviewMatches (validation engine : String) : Prop :=
  reviewValidateSource validation ∧ RustLifecycle.reviewEngineFromState.matches engine

instance (validation engine : String) : Decidable (reviewMatches validation engine) := by
  unfold reviewMatches
  infer_instance

def baselineMatches (validation engine : String) : Prop :=
  baselineValidateSource validation ∧ RustLifecycle.baselineEngineFromState.matches engine

instance (validation engine : String) : Decidable (baselineMatches validation engine) := by
  unfold baselineMatches
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem source_supported :
    reviewMatches validationSource RustLifecycle.engineSource ∨
      baselineMatches validationSource RustLifecycle.engineSource := by decide

noncomputable def checkedFromState (validation engine : String) (h : Hand) (l : Seat)
    (n : Option Seat) : Option (Except Error (Hand × Caches)) :=
  if reviewMatches validation engine then some (fromState h l n) else none

theorem checked_from_state (validation engine : String) (linked : reviewMatches validation engine)
    (h : Hand) (l : Seat) (n : Option Seat) (live : h.winner = none) :
    checkedFromState validation engine h l n =
      some ((restore ⟨h,l,n,none⟩).map (fun g => (g,cached g))) := by
  simp [checkedFromState,linked,from_state_eq h l n live]

noncomputable def checkedValidate (validation engine : String) (h : Hand) (l : Seat)
    (n : Option Seat) : Option (Except Error Unit) :=
  if reviewMatches validation engine then some (validateState h l n) else none

theorem checked_validate (validation engine : String) (linked : reviewMatches validation engine)
    (h : Hand) (l : Seat) (n : Option Seat) :
    checkedValidate validation engine h l n =
      some ((restore ⟨h,l,n,none⟩).map (fun _ => ())) := by
  simp [checkedValidate,linked,validate_state_eq]

end Truco.RustHandImport
