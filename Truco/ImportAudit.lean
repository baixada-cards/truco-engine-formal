import Truco.RustContract
import Truco.RustHandImport
import Truco.VerifiedValidator

/-! Audit of the direct hand constructor. The public Rust live-state validator
does not run the final match-winner guard used by the exported-state path.
This proof relates the two only on the domain of direct GameState inputs,
where no hand winner is supplied. -/
namespace Truco.ImportAudit
open Engine RustTransitionModel
open RustValidationExtracted (Check runChecks)

private theorem passed_check {checks : List Check} {test : Prop} {err : Error}
    (member : (test,err) ∈ checks) (ok : runChecks checks = .ok ()) : test := by
  classical
  induction checks with
  | nil => simp at member
  | cons first rest ih =>
    obtain ⟨p,e⟩ := first
    simp only [runChecks] at ok
    by_cases yes : p
    · simp only [yes,↓reduceIte] at ok
      rcases List.mem_cons.mp member with head | tail
      · exact (Prod.mk.inj head).1 ▸ yes
      · exact ih tail ok
    · simp [yes] at ok

private theorem live_score_check (h : Hand) (l : Seat) (n : Option Seat) :
    (¬ RustExtracted.scoreWinner h.score ≠ none, Error.invalidState) ∈
      RustLinkedChecks.liveChecks h l n := by
  classical
  simp [RustLinkedChecks.liveChecks,RustLinkedChecks.livePrechecks]

/-- Actual normalized live-body validation, with every check in source order. -/
noncomputable def liveValidation (h : Hand) (l : Seat) (n : Option Seat) : Except Error Unit :=
  VerifiedValidator.eval (VerifiedValidator.body VerifiedValidator.live h l n none true)

theorem live_validation_score {h : Hand} {l : Seat} {n : Option Seat}
    (ok : liveValidation h l n = .ok ()) : RustExtracted.scoreWinner h.score = none := by
  have passed : runChecks (RustLinkedChecks.liveChecks h l n) = .ok () := by
    rw [← VerifiedValidator.live_eq h l n none,VerifiedValidator.compile_correct]
    exact ok
  have valid := passed_check (live_score_check h l n) passed
  exact Classical.byContradiction valid

/-- For inputs representable by the direct hand API, the exported-state
guard with an empty match-winner cache is redundant. This includes every
failure of the live validator, in particular HAND_ALREADY_DECIDED. -/
theorem live_validation_eq (h : Hand) (l : Seat) (n : Option Seat)
    (live : h.winner = none) :
    liveValidation h l n = RustValidator.validateNormalized h l n none := by
  classical
  rw [← VerifiedValidator.validate]
  unfold VerifiedValidator.exported
  rw [live]
  simp only [VerifiedValidator.eval]
  change liveValidation h l n =
    (liveValidation h l n).bind (fun _ =>
      VerifiedValidator.eval (VerifiedValidator.reject (RustExtracted.scoreWinner h.score ≠ none ∨
        (none : Option Seat) ≠ none)))
  cases e : liveValidation h l n with
  | error => rfl
  | ok u =>
    cases u
    have score := live_validation_score e
    simp [VerifiedValidator.reject, VerifiedValidator.eval,score,Except.bind]

private theorem normalize_winner {h k : Hand}
    (ok : RustExtracted.normalizeTyped h = .ok k) : k.winner = h.winner := by
  rw [RustEquivalence.normalize_result ok]
  cases h.phase <;> rfl

/-- The public validator clones GameState, normalizes, and calls the live
validator. The raw numeric seat checks are included in the normalizer. -/
noncomputable def validateDirect (h : Hand) (l : Seat) (n : Option Seat) : Except Error Unit :=
  (RustNormalizeExtracted.normalize ⟨h,l,n,none⟩).bind fun normalized =>
    liveValidation normalized l n

theorem validate_direct_eq (h : Hand) (l : Seat) (n : Option Seat)
    (live : h.winner = none) :
    validateDirect h l n = (restore ⟨h,l,n,none⟩).map (fun _ => ()) := by
  rw [← RustHandImport.validate_state_eq]
  unfold validateDirect RustHandImport.validateState
  rw [RustNormalizeExtracted.normalize_eq]
  cases e : RustExtracted.normalizeTyped h with
  | error => rfl
  | ok k =>
    simp only [Except.bind]
    exact live_validation_eq k l n ((normalize_winner e).trans live)

/-- Direct construction uses that same live body, then initializes its
stored actor, leader and winner caches exactly as the Rust wrapper. -/
noncomputable def fromDirect (h : Hand) (l : Seat) (n : Option Seat) :
    Except Error (Hand × Caches) :=
  (RustNormalizeExtracted.normalize ⟨h,l,n,none⟩).bind fun normalized =>
    (liveValidation normalized l n).map fun _ =>
      (normalized, ⟨n,l,RustExtracted.firstLeader normalized.dealer normalized.rounds,none,none⟩)

theorem from_direct_model (h : Hand) (l : Seat) (n : Option Seat)
    (live : h.winner = none) :
    fromDirect h l n = RustHandImport.fromState h l n := by
  unfold fromDirect RustHandImport.fromState
  rw [RustNormalizeExtracted.normalize_eq]
  cases e : RustExtracted.normalizeTyped h with
  | error => rfl
  | ok k =>
    simp only [Except.bind]
    rw [live_validation_eq k l n ((normalize_winner e).trans live)]

theorem from_direct_eq (h : Hand) (l : Seat) (n : Option Seat)
    (live : h.winner = none) :
    fromDirect h l n = (restore ⟨h,l,n,none⟩).map (fun g => (g,cached g)) := by
  rw [from_direct_model h l n live,RustHandImport.from_state_eq h l n live]

theorem direct_replay {h g : Hand} {l : Seat} {n : Option Seat} {c : Caches}
    (live : h.winner = none) (ok : fromDirect h l n = .ok (g,c)) :
    c = cached g ∧ ∃ d s commands actual,
      newGame d s = .ok (.waiting d s) ∧
      Engine.replay (.waiting d s) commands = .ok actual ∧
      RustLifecycle.executeAll (RustMatchModel.encode (.waiting d s)) commands =
        .ok (RustMatchModel.encode actual) ∧ Reproduces actual (.seated g) := by
  rw [from_direct_model h l n live] at ok
  obtain ⟨cache,_,_,_⟩ := RustHandImport.accepted_replay live ok
  exact ⟨cache,RustHandImport.accepted_command_replay live ok⟩


/-- The exported constructor runs the exported validation procedure, repeats
the score-derived match-winner check, and stores the original hand winner
supplied by the caller. It returns the actual five redundant engine fields,
including the leader derived from the completed history. -/
noncomputable def fromExportDirect (e : Export) : Except Error (Hand × Caches) := do
  let h ← RustNormalizeExtracted.normalize e
  let _ ← VerifiedValidator.eval
    (VerifiedValidator.exported h e.leader e.nextPlayer e.matchWinner)
  let w := RustExtracted.scoreWinner h.score
  if e.matchWinner != w then throw .invalidState
  return (h, ⟨e.nextPlayer,e.leader,RustExtracted.firstLeader h.dealer h.rounds,e.hand.winner,w⟩)

theorem from_export_direct_eq (e : Export) :
    fromExportDirect e = (restore e).map (fun h => (h,cached h)) := by
  let checked := fun h : Hand =>
    (VerifiedValidator.eval
      (VerifiedValidator.exported h e.leader e.nextPlayer e.matchWinner)).map (fun _ => h)
  have eqRestore : ((RustNormalizeExtracted.normalize e).bind checked) = restore e := by
    rw [RustNormalizeExtracted.normalize_eq,← RustMatch.from_export]
    unfold checked RustMatch.fromExport
    simp only [VerifiedValidator.validate]
  let after : Hand → Except Error (Hand × Caches) := fun h =>
    if e.matchWinner != RustExtracted.scoreWinner h.score then .error Error.invalidState
    else .ok (h, Caches.mk e.nextPlayer e.leader (RustExtracted.firstLeader h.dealer h.rounds)
      e.hand.winner (RustExtracted.scoreWinner h.score))
  have eq : fromExportDirect e = (restore e).bind after := by
    rw [← eqRestore]
    unfold fromExportDirect checked after
    cases RustNormalizeExtracted.normalize e with
    | error => rfl
    | ok h =>
      simp only [Except.bind,Bind.bind]
      cases VerifiedValidator.eval
          (VerifiedValidator.exported h e.leader e.nextPlayer e.matchWinner) <;> rfl
  rw [eq]
  cases ok : restore e with
  | error => rfl
  | ok h =>
    obtain ⟨normalized,valid,leader,actor,win,_⟩ := restored.mp ok
    have handWin : e.hand.winner = h.winner := by
      rw [normalized]
      cases e.hand.phase <;> rfl
    have original : RustExtracted.firstLeader h.dealer h.rounds = !h.dealer :=
      RustEquivalence.first_leader_consistent h valid.board.chain
    simp [Except.bind,Except.map,after,RustEquivalence.score_winner,win,actor,leader,handWin,
      original,RustTransitionEquivalence.cache_fields h valid]

theorem accepted_export_replay {e : Export} {h : Hand} {c : Caches}
    (ok : fromExportDirect e = .ok (h,c)) :
    c = cached h ∧ ∃ actual rs, Dealt actual ∧ Fills h.rounds rs ∧
      restore actual.save = .ok {h with rounds := rs} := by
  rw [from_export_direct_eq] at ok
  cases r : restore e with
  | error => simp [Except.map,r] at ok
  | ok g =>
    simp [Except.map,r] at ok
    obtain ⟨hg,hc⟩ := ok
    subst g
    exact ⟨hc.symm,accepted_hand_replay r⟩


/-- The outer match constructor stores the Engine returned by the standalone
constructor. Model it on the actual cached pair rather than projecting the
engine to a hand and resynthesizing its caches afterward. -/
noncomputable def fromMatchDirect (s : SavedGame) : Except Error RustMatchModel.State :=
  if s.score true > 12 || s.score false > 12 ||
      (s.score true == 12 && s.score false == 12) then .error .invalidState
  else
    let w := RustExtracted.scoreWinner s.score
    if s.winner != w then .error .invalidState
    else match s.current with
    | none => .ok ⟨s.dealer,s.score,none,w⟩
    | some e => (fromExportDirect e).bind fun (h,c) =>
      if h.score true != s.score true || h.score false != s.score false then .error .invalidState
      else if c.matchWinner != w then .error .invalidState
      else
        let dealer := if c.handWinner.isSome then RustExtracted.otherPlayer h.dealer else h.dealer
        if s.dealer != dealer then .error .invalidState
        else .ok ⟨s.dealer,s.score,some (h,c),w⟩

theorem from_match_direct_eq (s : SavedGame) : fromMatchDirect s = RustContract.restoreMatch s := by
  unfold fromMatchDirect RustContract.restoreMatch
  rw [funext RustPipeline.hand_eq,funext RustMatchImport.from_export_eq,
    funext RustMatch.from_export]
  unfold RustMatchImport.fromState
  by_cases scores : (s.score true > 12 || s.score false > 12 ||
      (s.score true == 12 && s.score false == 12)) = true
  · rw [if_pos scores,if_pos scores]
    rfl
  · rw [if_neg scores,if_neg scores]
    by_cases win : (s.winner != RustExtracted.scoreWinner s.score) = true
    · rw [if_pos win,if_pos win]
      rfl
    · rw [if_neg win,if_neg win]
      cases eq : s.current with
      | none => rfl
      | some e =>
        simp only []
        rw [from_export_direct_eq]
        cases loaded : restore e with
        | error => rfl
        | ok h =>
          have v := (restored.mp loaded).2.1
          have cache := RustTransitionEquivalence.cache_fields h v
          have mw : (cached h).matchWinner = RustExtracted.scoreWinner h.score := by
            rw [cache,RustEquivalence.score_winner]
          have hw : (cached h).handWinner = h.winner := by rw [cache]
          simp only [Except.bind,Except.map,mw,hw]
          split
          · rfl
          · split
            · rfl
            · split <;> split <;> rfl

theorem from_match_spec (s : SavedGame) :
    fromMatchDirect s = (loadGame s).map RustMatchModel.encode := by
  rw [from_match_direct_eq,RustContract.restore_eq]


/-- An accepted outer match can use precisely the same command history in
the Rust and Lean lifecycle, from the supplied pre-hand scores. -/
theorem match_replay {s : SavedGame} {x : RustMatchModel.State}
    (ok : fromMatchDirect s = .ok x) :
    ∃ g, loadGame s = .ok g ∧ RustContract.AllSessions x g ∧
      ∃ d scores cs actual, newGame d scores = .ok (.waiting d scores) ∧
        replay (.waiting d scores) cs = .ok actual ∧
        RustLifecycle.executeAll (RustMatchModel.encode (.waiting d scores)) cs =
          .ok (RustMatchModel.encode actual) ∧ Reproduces actual g := by
  rw [from_match_direct_eq] at ok
  exact RustContract.restored ok

/-! Exact wrapper source checks. The review guards include the exported
validator branch before the hand-winner switch, direct live validation,
and the outer match's raw dealer check. The older baseline is recognized
separately, without asserting the review equivalence for it. -/
namespace Source
open Truco.VerifiedPlay (MethodWitness)
open Truco.RustHandImport (sourceSlice)

def reviewExport : MethodWitness :=
  ⟨2907, "\n    pub fn from_exported_state(exported: EngineState) -> Result<Self, EngineError> {\n",
    r#"        let state = normalize_state(exported.state)?;
        validate_exported_normalized_state(&state, exported.hand_winner, exported.match_winner)?;
        let match_winner = score_winner(&state.score);
        if exported.match_winner != match_winner {
            return Err(EngineError::InvalidInitialState);
        }

        Ok(Self {
            first_round_leader: first_round_leader(state.dealer, &state.completed_rounds),
            state,
            hand_winner: exported.hand_winner,
            match_winner,
        })"#⟩

def matchBody := r#"        if !matches!(state.next_dealer, 0 | 1) {
            return Err(EngineError::InvalidInitialState);
        }

        let winner = score_winner(&state.score);
        if state.winner != winner {
            return Err(EngineError::InvalidInitialState);
        }

        let current_hand = match state.current_hand {
            Some(current_hand) => {
                let engine = Engine::from_exported_state(current_hand)?;
                if engine.state().score != state.score {
                    return Err(EngineError::InvalidInitialState);
                }
                if engine.match_winner() != winner {
                    return Err(EngineError::InvalidInitialState);
                }
                // `next_dealer` only flips once the hand is over, so it must
                // match the embedded hand's dealer while play is live and be
                // the other player once the hand has been decided.
                let expected_dealer = if engine.is_hand_over() {
                    other_player(engine.state().dealer)
                } else {
                    engine.state().dealer
                };
                if state.next_dealer != expected_dealer {
                    return Err(EngineError::InvalidInitialState);
                }
                Some(engine)
            }
            None => None,
        };

        Ok(Self {
            next_dealer: state.next_dealer,
            score: state.score,
            current_hand,
            winner,
        })"#

def reviewMatch : MethodWitness :=
  ⟨379, "\n    pub fn from_state(state: MatchState) -> Result<Self, EngineError> {\n",
    "        validate_score(&state.score)?;\n" ++ matchBody⟩

def baselineExport : MethodWitness :=
  ⟨2894, reviewExport.header,
    r#"        let state = normalize_state(exported.state);
        validate_exported_engine_state(&state, exported.hand_winner, exported.match_winner)?;
        let match_winner = score_winner(&state.score);
        if exported.match_winner != match_winner {
            return Err(EngineError::InvalidInitialState);
        }

        Ok(Self {
            first_round_leader: first_round_leader(state.dealer, &state.completed_rounds),
            state,
            hand_winner: exported.hand_winner,
            match_winner,
        })"#⟩

def baselineMatch : MethodWitness :=
  ⟨347,reviewMatch.header,matchBody⟩

def exportedText := r#"pub(crate) fn validate_exported_normalized_state(
    state: &GameState,
    hand_winner: Option<Player>,
    match_winner: Option<Player>,
) -> Result<(), EngineError> {
    if match_winner.is_some_and(|player| !is_player(player)) {
        return Err(EngineError::InvalidInitialState);
    }
    if let Some(winner) = hand_winner {
        validate_finished_normalized_state(state, winner, match_winner)
    } else {
        validate_normalized_state(state)?;
        if score_winner(&state.score).is_some() || match_winner.is_some() {
            return Err(EngineError::InvalidInitialState);
        }
        Ok(())
    }
}
"#

def validatorMatches (v : String) : Prop :=
  sourceSlice v 14301 (VerifiedValidator.render VerifiedValidator.score) ∧
  sourceSlice v 14592 (VerifiedValidator.render VerifiedValidator.shared) ∧
  sourceSlice v 2519 (VerifiedValidator.render VerifiedValidator.live) ∧
  sourceSlice v 6425 (VerifiedValidator.render VerifiedValidator.finished) ∧
  sourceSlice v 612 exportedText

instance (v : String) : Decidable (validatorMatches v) := by
  unfold validatorMatches
  infer_instance

def reviewMatches (v engine gameMatch : String) : Prop :=
  RustHandImport.reviewMatches v engine ∧ validatorMatches v ∧
    reviewExport.matches engine ∧ reviewMatch.matches gameMatch

instance (v engine gameMatch : String) : Decidable (reviewMatches v engine gameMatch) := by
  unfold reviewMatches
  infer_instance

def baselineMatches (engine gameMatch : String) : Prop :=
  baselineExport.matches engine ∧ baselineMatch.matches gameMatch

instance (engine gameMatch : String) : Decidable (baselineMatches engine gameMatch) := by
  unfold baselineMatches
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem source_supported :
    reviewMatches RustHandImport.validationSource RustLifecycle.engineSource RustLifecycle.matchSource ∨
    baselineMatches RustLifecycle.engineSource RustLifecycle.matchSource := by decide


/-- Checked entry points only interpret the stricter review implementation.
The extraction of the normalizer, board and bidding helpers remains trusted. -/
noncomputable def checkedValidate (v engine gameMatch : String)
    (h : Hand) (l : Seat) (n : Option Seat) : Option (Except Error Unit) :=
  if reviewMatches v engine gameMatch then some (validateDirect h l n) else none

noncomputable def checkedDirect (v engine gameMatch : String)
    (h : Hand) (l : Seat) (n : Option Seat) : Option (Except Error (Hand × Caches)) :=
  if reviewMatches v engine gameMatch then some (fromDirect h l n) else none

noncomputable def checkedExport (v engine gameMatch : String)
    (e : Export) : Option (Except Error (Hand × Caches)) :=
  if reviewMatches v engine gameMatch then some (fromExportDirect e) else none

noncomputable def checkedMatch (v engine gameMatch : String)
    (s : SavedGame) : Option (Except Error RustMatchModel.State) :=
  if reviewMatches v engine gameMatch then some (fromMatchDirect s) else none

theorem checked_validate {v engine gameMatch : String} (linked : reviewMatches v engine gameMatch)
    (h : Hand) (l : Seat) (n : Option Seat) (live : h.winner = none) :
    checkedValidate v engine gameMatch h l n = some ((restore ⟨h,l,n,none⟩).map (fun _ => ())) := by
  simp [checkedValidate,linked,validate_direct_eq h l n live]

theorem checked_direct {v engine gameMatch : String} (linked : reviewMatches v engine gameMatch)
    (h : Hand) (l : Seat) (n : Option Seat) (live : h.winner = none) :
    checkedDirect v engine gameMatch h l n =
      some ((restore ⟨h,l,n,none⟩).map (fun g => (g,cached g))) := by
  simp [checkedDirect,linked,from_direct_eq h l n live]

theorem checked_export {v engine gameMatch : String} (linked : reviewMatches v engine gameMatch)
    (e : Export) :
    checkedExport v engine gameMatch e = some ((restore e).map (fun h => (h,cached h))) := by
  simp [checkedExport,linked,from_export_direct_eq]

theorem checked_match {v engine gameMatch : String} (linked : reviewMatches v engine gameMatch)
    (s : SavedGame) :
    checkedMatch v engine gameMatch s = some ((loadGame s).map RustMatchModel.encode) := by
  simp [checkedMatch,linked,from_match_spec]

end Source
end Truco.ImportAudit
