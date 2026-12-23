import TrucoRust
import Lean
import Truco

/-! Review revision only. Every ordinary function in the deterministic
engine modules has an explicit proof reference. The mapping is maintained
by review. The gate compares source order, review rows, displayed Lean
statements and axiom dependencies. Semantic relevance requires the body audit. Serializers in *_value are opaque parameters. -/
namespace Truco.Coverage
open Engine VerifiedValidator

/-- Isolate the score procedure from the shared board procedure. Its
result depends only on score, even for inconsistent boards. -/
theorem validate_score (h : Hand) (l : Seat) (n w : Option Seat) (p : Seat) :
    eval (body score h l n w p) =
      if validScores h.score then .ok () else .error .invalidState := by
  simp only [body,code,score,List.foldr_cons,List.foldr_nil,instruction,reject,eval]
  split <;> split <;> first | rfl | simp [validScores] at * <;> omega

end Truco.Coverage
#print axioms Truco.Coverage.validate_score
open Lean

private def inventory : List (String × String × List (String × Name)) := [
  ("actions.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/actions.rs"), [
    ("is_strategic", ``Truco.RustAtomic.strategic_predicate)]),
  ("cards.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/cards.rs"), [
    ("index", ``Truco.VerifiedRules.rank_rule),
    ("next_for_manilha", ``Truco.VerifiedRules.manilha_rule),
    ("manilha_strength", ``Truco.VerifiedRules.suit_rule),
    ("is_manilha", ``Truco.HelperAudit.manilha)]),
  ("state.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/state.rs"), [
    ("player", ``Truco.ApiCorrespondence.hands_player),
    ("award", ``Truco.ApiCorrespondence.score_award)]),
  ("error.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/error.rs"), [
    ("code", ``Truco.ApiCorrespondence.error_code)]),
  ("rules.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/rules.rs"), [
    ("compare_plays", ``Truco.MoveAudit.Rules.checked_compare),
    ("decide_hand_winner", ``Truco.MoveAudit.Rules.checked_winner),
    ("expected_round_leader", ``Truco.MoveAudit.Rules.checked_expected_leader),
    ("first_round_leader", ``Truco.InputCorrespondence.first_leader_field),
    ("next_raise_after", ``Truco.InputCorrespondence.next_raise_numeric),
    ("other_player", ``Truco.InputCorrespondence.other_numeric),
    ("score_triggers_eleven_hand", ``Truco.EngineMir.either_eq),
    ("both_players_on_eleven", ``Truco.EngineMir.both_eq),
    ("starting_hand_value", ``Truco.EngineMir.starting_eq),
    ("eleven_hand_decision_player", ``Truco.EngineMir.decision_eq),
    ("score_winner", ``Truco.EngineMir.winner_eq),
    ("compare_face_up_cards", ``Truco.InputCorrespondence.compare_face_up)]),
  ("validation.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/validation.rs"), [
    ("validate_state", ``Truco.ImportAudit.validate_direct_eq),
    ("validate_exported_normalized_state", ``Truco.VerifiedValidator.validate),
    ("normalize_state", ``Truco.RustNormalizeExtracted.normalize_eq),
    ("player_hand_mut", ``Truco.HelperAudit.select_hand),
    ("validate_normalized_state", ``Truco.ImportAudit.live_validation_eq),
    ("validate_finished_normalized_state", ``Truco.ValidatorCorrespondence.finished_result),
    ("accepted_raisers", ``Truco.RustBiddingEquivalence.accepted),
    ("pending_offers", ``Truco.RustBiddingEquivalence.pending_offers),
    ("ordinary_turn", ``Truco.InputCorrespondence.ordinary_turn_from_field),
    ("live_bidding_reachable", ``Truco.RustBiddingEquivalence.live_terms),
    ("finished_bidding_reachable", ``Truco.RustBiddingEquivalence.finished_terms),
    ("validate_state_players", ``Truco.InputCorrespondence.validate_players_iff),
    ("validate_score", ``Truco.Coverage.validate_score),
    ("validate_shared_normalized_state", ``Truco.ValidatorCorrespondence.shared_result),
    ("validate_round_leader_chain", ``Truco.RustBoardExtracted.check_leaders),
    ("validate_card_counts", ``Truco.RustBoardExtracted.check_counts),
    ("all_physical_cards", ``Truco.RustBoardExtracted.cards_eq),
    ("has_duplicate_physical_cards", ``Truco.RustBoardExtracted.physical_unique),
    ("has_duplicate_card_ids", ``Truco.RustBoardExtracted.ids_unique),
    ("is_player", ``Truco.EngineMir.valid_eq),
    ("raise_value_reachable_from", ``Truco.RustMatchImport.ladder),
    ("valid_completed_round_history", ``Truco.RustBoardExtracted.completed_round)]),
  ("engine.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/engine.rs"), [
    ("new_hand", ``Truco.RustLifecycle.new_hand_eq),
    ("from_state", ``Truco.ImportAudit.from_direct_eq),
    ("from_exported_state", ``Truco.ImportAudit.from_export_direct_eq),
    ("legal_actions", ``Truco.EngineCorrespondence.numeric_legal_actions),
    ("strategic_legal_actions", ``Truco.EngineCorrespondence.numeric_strategic_actions),
    ("current_player", ``Truco.RustContract.Direct.getters),
    ("hand_winner", ``Truco.RustContract.Direct.getters),
    ("match_winner", ``Truco.RustContract.Direct.getters),
    ("is_hand_over", ``Truco.RustContract.Direct.getters),
    ("is_match_over", ``Truco.RustContract.Direct.getters),
    ("legal_actions_for_current_player", ``Truco.RustContract.Direct.menu_eq),
    ("strategic_legal_actions_for_current_player", ``Truco.RustContract.Direct.menu_eq),
    ("apply_action_for_current_player", ``Truco.RustContract.Direct.play_eq),
    ("apply_action", ``Truco.EngineCorrespondence.numeric_apply_action),
    ("public_state", ``Truco.RustViews.hand_public),
    ("public_state_value", ``Truco.EngineCorrespondence.public_state_value),
    ("player_view", ``Truco.RustViews.hand_private),
    ("export_state", ``Truco.EngineCorrespondence.export_state),
    ("state", ``Truco.InterfaceAudit.hand_state),
    ("ensure_active_turn", ``Truco.EngineCorrespondence.numeric_active_turn),
    ("hidden_play_allowed", ``Truco.EngineCorrespondence.hidden_allowed),
    ("raise_available", ``Truco.VerifiedOffer.raw_fresh_eq),
    ("re_raise_available", ``Truco.VerifiedOffer.raw_counter_eq),
    ("apply_play", ``Truco.MoveAudit.HandStores.play_caches),
    ("apply_raise", ``Truco.MoveAudit.HandStores.offer_caches),
    ("apply_accept_raise", ``Truco.VerifiedResponse.accept_raise),
    ("apply_fold", ``Truco.VerifiedResponse.fold_raise),
    ("apply_accept_eleven", ``Truco.VerifiedResponse.accept_eleven),
    ("apply_fold_eleven", ``Truco.VerifiedResponse.fold_eleven),
    ("apply_concede_hand", ``Truco.VerifiedResponse.concede_hand),
    ("resolve_round", ``Truco.EngineCorrespondence.resolve_round),
    ("end_hand", ``Truco.EngineCorrespondence.end_hand),
    ("filter_strategic_actions", ``Truco.EngineCorrespondence.strategic_filter)]),
  ("game_match.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/game_match.rs"), [
    ("from_state", ``Truco.ApiCorrespondence.match_from_state),
    ("new", ``Truco.RustLifecycle.initial_eq),
    ("score", ``Truco.InterfaceAudit.getters_eq),
    ("winner", ``Truco.InterfaceAudit.getters_eq),
    ("current_hand", ``Truco.ApiCorrespondence.current_hand),
    ("dealer_for_next_hand", ``Truco.InterfaceAudit.getters_eq),
    ("start_hand", ``Truco.InterfaceAudit.start_native_eq),
    ("current_player", ``Truco.ApiCorrespondence.current_player),
    ("public_view", ``Truco.RustViews.match_public),
    ("player_view", ``Truco.RustViews.match_private),
    ("export_state", ``Truco.RustViews.match_export),
    ("legal_actions_for_current_player", ``Truco.RustMatchEquivalence.match_query_current),
    ("strategic_legal_actions_for_current_player", ``Truco.RustMatchEquivalence.match_query_current),
    ("apply_action_for_current_player", ``Truco.RustMatchEquivalence.match_step_current),
    ("legal_actions", ``Truco.RustSession.query_eq),
    ("strategic_legal_actions", ``Truco.RustSession.query_eq),
    ("apply_action", ``Truco.RustMatchModel.numeric_action),
    ("active_hand", ``Truco.ApiCorrespondence.active_hand),
    ("active_hand_mut", ``Truco.ApiCorrespondence.active_hand),
    ("sync_from_active_hand", ``Truco.ApiCorrespondence.sync_from_active_hand)]),
  ("api.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/api.rs"), [
    ("new", ``Truco.RustApi.new_eq),
    ("from_state", ``Truco.ApiCorrespondence.api_from_state),
    ("public_view", ``Truco.RustApi.public_eq),
    ("export_state", ``Truco.RustApi.export_eq),
    ("export_state_value", ``Truco.ValueAudit.export_value),
    ("start_hand", ``Truco.RustApi.start_eq),
    ("legal_actions_for_current_player", ``Truco.RustApi.legal_current_eq),
    ("legal_actions_for_current_player_value", ``Truco.ValueAudit.menu_value),
    ("player_view", ``Truco.RustApi.player_eq),
    ("player_view_value", ``Truco.ValueAudit.player_value),
    ("apply_action_for_current_player", ``Truco.RustApi.current_eq),
    ("apply_action_for_current_player_value", ``Truco.ValueAudit.action_value)]),
  ("engine_types.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/engine_types.rs"), []),
  ("match_types.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/match_types.rs"), []),
  ("lib.rs", include_str (Truco.RustInputs.root / "crates/truco-engine/src/lib.rs"), [])]

private def functions (body : String) : List String :=
  let production := ((body.splitOn "#[cfg(test)]").headD "")
  (production.splitOn "\n").filterMap fun line => do
    let head := (line.trim.splitOn "fn ")
    guard (head.length == 2)
    pure (((head[1]!.splitOn "(").headD "").trim)

private def reviews := [include_str "audit-engine.md", include_str "audit-inputs.md",
  include_str "audit-api.md"]

private def reviewRows (file : String) : List String :=
  reviews.flatMap fun report =>
    ((report.splitOn ("## " ++ file ++ "\n")).drop 1).flatMap fun chunk =>
      let part := ((chunk.splitOn "\n## ").headD "")
      (part.splitOn "\n").filterMap fun line =>
        if line.startsWith "| `" then some (String.intercalate " | " ((line.splitOn " | ").take 2))
        else none

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let mut targets := #[]
  let mut report := "# Reviewed Lean statements\n\nTheorem types printed by Lean for the function reviews in [engine](audit-engine.md), [inputs](audit-inputs.md) and [API](audit-api.md). Definitions and their Rust interpretation also require review.\n"
  for (file, body, rows) in inventory do
    let names := functions body
    unless names == rows.map Prod.fst do
      throwError "Rust function inventory changed in {file}: {names}"
    let expected := rows.map fun (m,d) => "| `" ++ m ++ "` | `" ++ (d.toString.drop 6) ++ "`"
    unless reviewRows file == expected do
      throwError "Review rows do not match {file}: {reviewRows file}"
    if !rows.isEmpty then report := report ++ s!"\n## {file}\n"
    for (method, declaration) in rows do
      unless (env.find? declaration).any (fun c => c matches .thmInfo _) do
        throwError "{file} {method} needs a theorem, got {declaration}"
      let some info := env.find? declaration | throwError "Missing {declaration}"
      let ty ← Elab.Command.liftTermElabM do Meta.ppExpr info.type
      report := report ++ s!"\n### `{method}`\n\n`{declaration}`\n\n```lean\n{ty.pretty 110}\n```\n"
      targets := targets.push declaration
  let (_, deps) := ((targets.forM CollectAxioms.collect).run env).run {}
  for ax in deps.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Unexpected axiom in coverage inventory: {ax}"
  unless report == (include_str "audit-statements.md") do
    IO.FS.writeFile ".lake/current-statements.md" report
    throwError "Reviewed statements changed. Compare audit-statements.md with .lake/current-statements.md and review each affected body and theorem."
  logInfo m!"Checked {targets.size} function mappings, review rows and Lean statements across {inventory.length} modules."
