import Truco.RustLinkedProof

/-! Syntax witnesses for the candidate validator. Each opcode stands for a
fixed Rust validation idiom. The comparison with the source lives in
ReviewAudit.lean because the original published pin lacks these functions. -/
namespace Truco.VerifiedValidator
open Engine RustValidationExtracted
inductive Op where
  | scoreLimit | callScore | ladder | sizes | exclusive | rounds | prefixResult | chain | opening | duplicates | counts | callShared | liveScore | both | noRaises | eleven | leader | lead | offer | choice | liveBids | verdict | turn | ended | noPending | resolved | pastBids | champion

def Op.text : Op → String
  | .scoreLimit => "    if score.zero > MATCH_TARGET\n        || score.one > MATCH_TARGET\n        || (score.zero == MATCH_TARGET && score.one == MATCH_TARGET)\n    {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .callScore => "    validate_score(&state.score)?;\n"
  | .ladder => "    if !RAISE_LADDER.contains(&state.hand_value) {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .sizes => "    if state.completed_rounds.len() > 3 || state.current_round.plays.len() > 1 {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .exclusive => "    if state.pending_decision.is_some() && state.pending_raise.is_some() {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .rounds => "    if state\n        .completed_rounds\n        .iter()\n        .any(|round| !valid_completed_round_history(round, state))\n    {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .prefixResult => "    // A hand cannot produce a third round if the first two already decided it.\n    if state.completed_rounds.len() == 3\n        && decide_hand_winner(\n            &state.completed_rounds[..2],\n            state.completed_rounds[0].leader,\n        )\n        .is_some()\n    {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .chain => "    validate_round_leader_chain(state)?;\n"
  | .opening => "    let first_round_plays = state\n        .completed_rounds\n        .first()\n        .map_or(state.current_round.plays.as_slice(), |round| {\n            round.plays.as_slice()\n        });\n    if first_round_plays\n        .iter()\n        .any(|play| matches!(play.visibility, Visibility::Down))\n    {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .duplicates => "    if has_duplicate_physical_cards(state) || has_duplicate_card_ids(state) {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .counts => "    validate_card_counts(state)?;\n"
  | .callShared => "    validate_shared_normalized_state(state)?;\n"
  | .liveScore => "    // A live hand cannot exist once the match is decided.\n    if score_winner(&state.score).is_some() {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .both => "    if both_players_on_eleven(&state.score) {\n        if state.hand_value != starting_hand_value(&state.score) {\n            return Err(EngineError::InvalidInitialState);\n        }\n        if state.pending_decision.is_some() {\n            return Err(EngineError::InvalidInitialState);\n        }\n    }\n"
  | .noRaises => "    // Raises are forbidden for the whole hand whenever any player is on 11,\n    // and a one-player-at-11 hand is worth 1 only while the decision is open\n    // (accepting makes it 3; folding ends it).\n    if score_triggers_eleven_hand(&state.score)\n        && (state.pending_raise.is_some() || state.last_raised_by.is_some())\n    {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .eleven => "    if eleven_hand_decision_player(&state.score).is_some() {\n        let expected_value = if state.pending_decision.is_some() {\n            INITIAL_HAND_VALUE\n        } else {\n            ELEVEN_AUTO_HAND_VALUE\n        };\n        if state.hand_value != expected_value {\n            return Err(EngineError::InvalidInitialState);\n        }\n    }\n"
  | .leader => "    let expected_leader = expected_round_leader(state.dealer, &state.completed_rounds);\n    if state.current_round.leader != expected_leader {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .lead => "    if let Some(play) = state.current_round.plays.first() {\n        if play.player != state.current_round.leader {\n            return Err(EngineError::InvalidInitialState);\n        }\n    }\n"
  | .offer => "    if let Some(pending_raise) = &state.pending_raise {\n        if !raise_value_reachable_from(state.hand_value, pending_raise.previous_value) {\n            return Err(EngineError::InvalidInitialState);\n        }\n        if state.last_raised_by != Some(pending_raise.raised_by) {\n            return Err(EngineError::InvalidInitialState);\n        }\n        let expected_to = next_raise_after(pending_raise.previous_value)\n            .ok_or(EngineError::InvalidInitialState)?;\n        if pending_raise.to != expected_to {\n            return Err(EngineError::InvalidInitialState);\n        }\n    } else if state.hand_value == 1 {\n        if state.last_raised_by.is_some() {\n            return Err(EngineError::InvalidInitialState);\n        }\n    } else if state.last_raised_by.is_none() && !score_triggers_eleven_hand(&state.score) {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .choice => "    if let Some(decision) = &state.pending_decision {\n        let expected_decision_player =\n            eleven_hand_decision_player(&state.score).ok_or(EngineError::InvalidInitialState)?;\n        if decision.player != expected_decision_player\n            || !state.completed_rounds.is_empty()\n            || !state.current_round.plays.is_empty()\n        {\n            return Err(EngineError::InvalidInitialState);\n        }\n    }\n"
  | .liveBids => "    if !live_bidding_reachable(state) {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .verdict => "    if decide_hand_winner(\n        &state.completed_rounds,\n        first_round_leader(state.dealer, &state.completed_rounds),\n    )\n    .is_some()\n    {\n        return Err(EngineError::HandAlreadyDecided);\n    }\n"
  | .turn => "    let expected_next_player = if let Some(decision) = &state.pending_decision {\n        Some(decision.player)\n    } else if let Some(pending_raise) = &state.pending_raise {\n        Some(other_player(pending_raise.raised_by))\n    } else if state.current_round.plays.is_empty() {\n        Some(state.current_round.leader)\n    } else {\n        Some(other_player(state.current_round.plays[0].player))\n    };\n\n    if state.next_player != expected_next_player {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .ended => "    if !is_player(hand_winner) || state.next_player.is_some() {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .noPending => "    if state.pending_decision.is_some() || state.pending_raise.is_some() {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .resolved => "    if let Some(resolved_winner) = decide_hand_winner(\n        &state.completed_rounds,\n        first_round_leader(state.dealer, &state.completed_rounds),\n    ) {\n        if resolved_winner != hand_winner || !state.current_round.plays.is_empty() {\n            return Err(EngineError::InvalidInitialState);\n        }\n    }\n"
  | .pastBids => "    if !finished_bidding_reachable(state, hand_winner) {\n        return Err(EngineError::InvalidInitialState);\n    }\n"
  | .champion => "    if match_winner != score_winner(&state.score) {\n        return Err(EngineError::InvalidInitialState);\n    }\n"

structure Procedure where
  signature : String
  body : List (Op × Bool)

def render (p : Procedure) :=
  p.signature ++ String.join (p.body.map fun (op,blank) =>
    op.text ++ (if blank then "\n" else "")) ++ "    Ok(())\n}\n"

def score : Procedure :=
  ⟨"pub(crate) fn validate_score(score: &Score) -> Result<(), EngineError> {\n", [
    (.scoreLimit, false)]⟩

def shared : Procedure :=
  ⟨"fn validate_shared_normalized_state(state: &GameState) -> Result<(), EngineError> {\n", [
    (.callScore, false),
    (.ladder, false),
    (.sizes, false),
    (.exclusive, false),
    (.rounds, false),
    (.prefixResult, false),
    (.chain, false),
    (.opening, false),
    (.duplicates, false),
    (.counts, true)]⟩

def live : Procedure :=
  ⟨"pub(crate) fn validate_normalized_state(state: &GameState) -> Result<(), EngineError> {\n", [
    (.callShared, true),
    (.liveScore, true),
    (.both, true),
    (.noRaises, false),
    (.eleven, true),
    (.leader, true),
    (.lead, true),
    (.offer, true),
    (.choice, true),
    (.liveBids, true),
    (.verdict, true),
    (.turn, true)]⟩

def finished : Procedure :=
  ⟨"fn validate_finished_normalized_state(\n    state: &GameState,\n    hand_winner: Player,\n    match_winner: Option<Player>,\n) -> Result<(), EngineError> {\n", [
    (.callShared, true),
    (.ended, false),
    (.noPending, true),
    (.leader, true),
    (.lead, true),
    (.resolved, true),
    (.pastBids, true),
    (.champion, true)]⟩

/-- The accepted source idioms have no effects except validation errors.
A return exits the procedure immediately, including inside an if or ? call. -/
inductive Block where
  | skip
  | require (pass : Prop) (err : Error)
  | seq (first second : Block)
  | branch (test : Prop) (yes no : Block)

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def eval : Block → Except Error Unit
  | .skip => .ok ()
  | .require pass e => if pass then .ok () else .error e
  | .seq a b => (eval a).bind (fun _ => eval b)
  | .branch p a b => if p then eval a else eval b

def compile : Block → List Check
  | .skip => []
  | .require pass err => [(pass,err)]
  | .seq a b => compile a ++ compile b
  | .branch p a b => if p then compile a else compile b

theorem continuation (b : Block) (rest : List Check) :
    runChecks (compile b ++ rest) = (eval b).bind (fun _ => runChecks rest) := by
  induction b generalizing rest with
  | skip => rfl
  | require p e => by_cases ok : p <;> simp [compile,runChecks,eval,ok,Except.bind]
  | seq a b ha hb =>
    rw [compile,List.append_assoc,ha,hb,eval]
    cases eval a <;> rfl
  | branch p a b ha hb => by_cases ok : p <;> simp [compile,eval,ok,ha,hb]

theorem compile_correct (b : Block) : runChecks (compile b) = eval b := by
  have e := continuation b []
  rw [List.append_nil] at e
  rw [e]
  cases eval b with
  | error => rfl
  | ok u => cases u; rfl

def reject (p : Prop) : Block := .require (¬p) .invalidState

def code (p : Procedure) (meaning : Op → Block) : Block :=
  p.body.foldr (fun i tail => .seq (meaning i.1) tail) .skip

open RustExtracted RustValidator
def instruction (h : Hand) (l : Seat) (n w : Option Seat) (winner : Seat)
    (callScore callShared : Block) : Op → Block
  | .scoreLimit => reject (h.score true > 12 ∨ h.score false > 12 ∨ (h.score true = 12 ∧ h.score false = 12))
  | .callScore => callScore
  | .ladder => reject False -- Stake has exactly the ladder's five constructors.
  | .sizes => reject (h.rounds.length > 3) -- the lead is an Option
  | .exclusive => reject (decision h ≠ none ∧ pending h ≠ none)
  | .rounds => reject (¬ ∀ r ∈ h.rounds, RustBoardExtracted.roundValid h.turnup.rank r = true)
  | .prefixResult => reject (¬prefixCheck h)
  | .chain => .require (RustBoardExtracted.checkLeaders h = true) .invalidState
  | .opening =>
    let plays := (h.rounds.head?.map Round.plays).getD h.lead.toList
    reject (¬ ∀ x ∈ plays, x.down = false)
  | .duplicates => reject (¬ RustBoardExtracted.duplicateFaces h = false ∨ ¬ RustBoardExtracted.duplicateIds h = false)
  | .counts => .require (RustBoardExtracted.checkCounts h = true) .invalidState
  | .callShared => callShared
  | .liveScore => reject (scoreWinner h.score ≠ none)
  | .both => .branch (bothEleven h.score = true)
      (.seq (reject (h.stake.points ≠ startingValue h.score)) (reject (decision h ≠ none))) .skip
  | .noRaises => reject (RustExtracted.eleven h.score = true ∧ (pending h ≠ none ∨ h.last ≠ none))
  | .eleven => .branch (decisionPlayer h.score ≠ none)
      (reject (h.stake.points ≠ if decision h ≠ none then 1 else 3)) .skip
  | .leader => reject (l ≠ expectedLeader h.dealer h.rounds)
  | .lead => match h.lead with | some a => reject (a.player ≠ l) | none => .skip
  | .offer => match pending h with
    | some o =>
      let target := nextRaise o.previous.points
      .seq (reject (¬ RustMatchImport.walk o.previous.points raiseLadder.length (some h.stake.points) = some true))
        (.seq (reject (h.last ≠ some o.bySeat))
          (.seq (.require (target ≠ none) .invalidState) (reject (some o.target.points ≠ target))))
    | none => .branch (h.stake = .one) (reject (h.last ≠ none))
        (reject (h.last = none ∧ RustExtracted.eleven h.score = false))
  | .choice => match decision h with
    | some q =>
      let expected := decisionPlayer h.score
      .seq (.require (expected ≠ none) .invalidState)
        (reject (some q ≠ expected ∨ h.rounds ≠ [] ∨ h.lead ≠ none))
    | none => .skip
  | .liveBids => reject (¬ RustBiddingExtracted.live h = true)
  | .verdict => .require (¬ originalWinner h h.rounds ≠ none) .handOver
  | .turn => reject (n ≠ nextFromFields h l)
  | .ended => reject (n ≠ none)
  | .noPending => reject (decision h ≠ none ∨ pending h ≠ none)
  | .resolved => match originalWinner h h.rounds with
    | some q => reject (q ≠ winner ∨ h.lead ≠ none)
    | none => .skip
  | .pastBids => reject (¬ RustBiddingExtracted.finished h winner = true)
  | .champion => reject (w ≠ scoreWinner h.score)

def body (p : Procedure) (h : Hand) (l : Seat) (n w : Option Seat) (winner : Seat) :=
  let env := instruction h l n w winner
  let onScore := code score (env .skip .skip)
  let onShared := code shared (env onScore .skip)
  code p (env onScore onShared)

theorem shared_eq (h : Hand) (l : Seat) (n w : Option Seat) (p : Seat) :
    compile (body shared h l n w p) = RustLinkedChecks.sharedChecks h := by rfl

theorem live_eq (h : Hand) (l : Seat) (n w : Option Seat) :
    compile (body live h l n w true) = RustLinkedChecks.liveChecks h l n := by
  simp only [body,code,shared,score,RustLinkedChecks.sharedChecks,RustLinkedChecks.scoreChecks,live,List.foldr_cons,List.foldr_nil,instruction,compile,reject,
    RustLinkedChecks.liveChecks,RustLinkedChecks.livePrechecks,RustLinkedChecks.liveNextChecks,
    RustLinkedChecks.liveVerdictChecks,List.append_nil,List.append_assoc]
  by_cases b : bothEleven h.score = true <;> by_cases d : decisionPlayer h.score ≠ none <;>
    simp only [b,d,↓reduceIte] <;> cases h.lead <;> cases pending h <;> cases decision h <;>
    simp only [compile, List.append_nil] <;> try rfl
  all_goals by_cases k : h.stake = .one <;> simp [k]

theorem finished_eq (h : Hand) (l : Seat) (n w : Option Seat) (p : Seat) :
    compile (body finished h l n w p) = RustLinkedChecks.finishedChecks h l n w p := by
  simp only [body,code,shared,score,RustLinkedChecks.sharedChecks,RustLinkedChecks.scoreChecks,finished,List.foldr_cons,List.foldr_nil,instruction,compile,reject,
    RustLinkedChecks.finishedChecks,List.append_nil,List.append_assoc]
  cases h.lead <;> cases originalWinner h h.rounds <;> rfl

def exported (h : Hand) (l : Seat) (n w : Option Seat) : Block :=
  match h.winner with
  | some p => body finished h l n w p
  | none => .seq (body live h l n w true) (reject (scoreWinner h.score ≠ none ∨ w ≠ none))

theorem exported_eq (h : Hand) (l : Seat) (n w : Option Seat) :
    compile (exported h l n w) = RustLinkedChecks.exportedChecks h l n w := by
  unfold exported RustLinkedChecks.exportedChecks
  cases h.winner with
  | some p => exact finished_eq h l n w p
  | none => simp only [compile, live_eq, reject]

theorem validate (h : Hand) (l : Seat) (n w : Option Seat) :
    eval (exported h l n w) = RustValidator.validateNormalized h l n w := by
  rw [← compile_correct, exported_eq, RustLinkedChecks.checks_eq, extracted_checks]

end
end Truco.VerifiedValidator
