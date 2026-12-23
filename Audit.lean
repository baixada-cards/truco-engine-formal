import TrucoRust
import Lean
import Truco


#print axioms Truco.Engine.face_order
#print axioms Truco.Engine.current_action
#print axioms Truco.Engine.step_iff
#print axioms Truco.Engine.tally_agrees
#print axioms Truco.Engine.validated
#print axioms Truco.Engine.valid_trace
#print axioms Truco.Engine.trace_inventory
#print axioms Truco.Engine.strategic_progress
#print axioms Truco.Engine.hidden_choice
#print axioms Truco.Engine.live_roundtrip
#print axioms Truco.Engine.game_roundtrip
#print axioms Truco.Engine.finite_match
#print axioms Truco.Engine.maximal_iff
#print axioms Truco.Engine.can_finish

#print axioms Truco.Engine.waiting_completeInventory
#print axioms Truco.Engine.waiting_completeRounds
#print axioms Truco.Engine.history_iff_replay
#print axioms Truco.Engine.record_replay
#print axioms Truco.Engine.hidden_step
#print axioms Truco.Engine.Chance.deal_support
#print axioms Truco.RustEquivalence.compare_plays
#print axioms Truco.RustEquivalence.hand_winner

#print axioms Truco.Engine.complete_summaries
#print axioms Truco.RustEquivalence.next_raise
#print axioms Truco.RustEquivalence.close_score
#print axioms Truco.RustEquivalence.pending_offers
#print axioms Truco.Engine.finishedAwardWitness
#print axioms Truco.RustEquivalence.live_pending

#print axioms Truco.Engine.fill_hand
#print axioms Truco.Engine.accepted_hand_replay
#print axioms Truco.Engine.accepted_snapshot_replay
#print axioms Truco.Engine.Wire.accepted_json_replay
#print axioms Truco.RustEquivalence.normalize_before_shape
#print axioms Truco.RustTransitionEquivalence.apply_action
#print axioms Truco.RustTransitionEquivalence.apply_cached
#print axioms Truco.RustTransitionEquivalence.replay_equivalence
#print axioms Truco.RustMatchEquivalence.match_step_current
#print axioms Truco.RustMatch.load_and_run
#print axioms Truco.RustMatch.import_replay

#print axioms Truco.RustMatchModel.numeric_action
#print axioms Truco.RustMatchModel.import_and_execute
#print axioms Truco.Engine.OpeningEvidence.old_pending_unreachable
#print axioms Truco.Engine.OpeningEvidence.old_accepted_unreachable
#print axioms Truco.Engine.OpeningEvidence.corrected_pending_reachable
#print axioms Truco.Engine.OpeningEvidence.corrected_accepted_reachable
#print axioms Truco.RustDispatch.step_eq
#print axioms Truco.RustActionContract.counteroffer_defined
#print axioms Truco.RustActionContract.dispatch_move
#print axioms Truco.RustActionContract.listed_iff
#print axioms Truco.RustMenus.legal_query
#print axioms Truco.RustResponseEquivalence.accept_raise_plan
#print axioms Truco.RustResponseEquivalence.accept_eleven_plan
#print axioms Truco.RustResponseEquivalence.fold_raise_plan
#print axioms Truco.RustResponseEquivalence.fold_eleven_plan
#print axioms Truco.RustResponseEquivalence.concede_plan
#print axioms Truco.RustPlayEquivalence.play_model
#print axioms Truco.RustPlayEquivalence.play_cache
#print axioms Truco.RustOfferCreation.apply_body_eq
#print axioms Truco.RustNormalizeExtracted.typed_players
#print axioms Truco.RustNormalizeExtracted.normalize_eq
#print axioms Truco.RustBiddingEquivalence.loop_stable
#print axioms Truco.RustBiddingEquivalence.finished
#print axioms Truco.RustLinkedChecks.checks_eq
#print axioms Truco.RustValidationExtracted.extracted_checks
#print axioms Truco.RustMatchImport.from_state_eq
#print axioms Truco.RustMatchImport.from_export_eq
#print axioms Truco.RustWire.byte_iff
#print axioms Truco.RustWire.seat_iff
#print axioms Truco.RustWire.stake_iff
#print axioms Truco.RustPipeline.action_eq
#print axioms Truco.RustPipeline.hand_eq
#print axioms Truco.RustPipeline.load_eq
#print axioms Truco.RustPipeline.run_eq
#print axioms Truco.RustPipeline.accepted_replay
#print axioms Truco.VerifiedSchema.compile_correct
#print axioms Truco.VerifiedSchema.arity
#print axioms Truco.VerifiedSchema.match_eq
#print axioms Truco.VerifiedSchema.state_source
#print axioms Truco.VerifiedSchema.cards_source
#print axioms Truco.VerifiedSchema.match_types_source
#print axioms Truco.VerifiedAction.source_eq
#print axioms Truco.VerifiedAction.correct
#print axioms Truco.VerifiedAction.decoder_eq
#print axioms Truco.VerifiedRules.compile_correct
#print axioms Truco.VerifiedRules.source_rank
#print axioms Truco.VerifiedRules.source_next
#print axioms Truco.VerifiedRules.source_suit
#print axioms Truco.VerifiedRulesScore.execute_correct
#print axioms Truco.VerifiedRulesScore.decision_correct
#print axioms Truco.VerifiedRulesScore.winner_rule
#print axioms Truco.VerifiedDispatch.parsed_engine_source
#print axioms Truco.VerifiedDispatch.compile_program_correct
#print axioms Truco.VerifiedDispatch.source_step
#print axioms Truco.ByteJson.parse_complete
#print axioms Truco.ByteJson.unicode_scalar
#print axioms Truco.ByteJson.lexical_float_exponent
#print axioms Truco.VerifiedBytes.load_eq
#print axioms Truco.VerifiedBytes.run_eq
#print axioms Truco.VerifiedBytes.replay_of_bytes
#print axioms Truco.VerifiedBytes.action_eq
#print axioms Truco.VerifiedBytes.source_action_eq
#print axioms Truco.VerifiedBytes.handler_eq

example : Truco.RustInputs.root = System.FilePath.mk (include_str ".lake/engine-path") := by rfl

-- Re-read the source at audit time even when Lake reuses cached oleans.
example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/actions.rs")) =
    Truco.VerifiedAction.source := by rfl
example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/state.rs")) =
    Truco.VerifiedSchema.stateSource := by rfl
example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/match_types.rs")) =
    Truco.VerifiedSchema.match_typesSource := by rfl
example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/cards.rs")) =
    Truco.VerifiedRules.cardsSource := by rfl
example : Truco.VerifiedRules.cardsSource = Truco.VerifiedSchema.cardsSource := by rfl
example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/rules.rs")) =
    Truco.VerifiedRulesScore.rulesSource := by rfl
example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/lib.rs")) =
    Truco.VerifiedRulesScore.libSource := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
example : Truco.VerifiedDispatch.parseProgram
    (include_str (Truco.RustInputs.root / "crates/truco-engine/src/engine.rs")) =
    some Truco.VerifiedDispatch.actualProgram := by decide

example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/engine.rs")) =
    Truco.VerifiedDispatch.engineSource := by rfl
example : Truco.VerifiedOffer.librarySource = Truco.VerifiedRulesScore.libSource := by rfl
#print axioms Truco.VerifiedValidator.compile_correct
#print axioms Truco.VerifiedValidator.validate
#print axioms Truco.VerifiedOffer.source_offer_step_full
#print axioms Truco.VerifiedPlay.source_step
#print axioms Truco.VerifiedResponse.compile_correct
#print axioms Truco.VerifiedResponse.source_end_projection
#print axioms Truco.VerifiedHandlers.step
example : Truco.VerifiedResponse.libSource = Truco.VerifiedRulesScore.libSource := by rfl
example : Truco.VerifiedResponse.rulesSource = Truco.VerifiedRulesScore.rulesSource := by rfl

example : Truco.EngineMir.source = (include_str ".lake/rules.mir") := by rfl
#print axioms Truco.EngineMir.checked
#print axioms Truco.EngineMir.valid_eq
#print axioms Truco.EngineMir.other_eq
#print axioms Truco.EngineMir.either_eq
#print axioms Truco.EngineMir.both_eq
#print axioms Truco.EngineMir.stake_eq
#print axioms Truco.EngineMir.decision_eq
#print axioms Truco.EngineMir.winner_eq

-- Check the compiler image and registry inputs again even on warm Lake builds.
example : Truco.VerifiedMenu.stateSource = Truco.VerifiedSchema.stateSource := by rfl
example : Truco.VerifiedMenu.rulesSource = Truco.VerifiedRulesScore.rulesSource := by rfl
example : Truco.SerdeMir.source = (include_str ".lake/hex.mir") := by rfl
example : Truco.SerdeScan.deSource = (include_str ".lake/serde_json/src/de.rs") := by rfl
example : Truco.SerdeScan.readSource = (include_str ".lake/serde_json/src/read.rs") := by rfl
section
open Truco.SerdeInteger.Sources
example : jsonDe = Truco.SerdeScan.deSource := by rfl
example : valueDe = (include_str ".lake/serde_json/src/value/de.rs") := by rfl
example : numberSource = (include_str ".lake/serde_json/src/number.rs") := by rfl
example : coreImpl = (include_str ".lake/serde_core/src/de/impls.rs") := by rfl
example : coreVisitor = (include_str ".lake/serde_core/src/de/mod.rs") := by rfl
example : lockSource = (include_str (Truco.RustInputs.root / "Cargo.lock")) := by rfl
example : oracleSource = (include_str "oracle.rs") := by rfl
end

example : Truco.SerdeVisitor.valueSource = Truco.SerdeInteger.Sources.valueDe := by rfl
#print axioms Truco.SerdeChunk.fast_eq
#print axioms Truco.SerdeString.read_eq
#print axioms Truco.SerdeVisitor.visitor_eq
#print axioms Truco.VerifiedBytes.fromSlice_eq
#print axioms Truco.VerifiedBytes.projected_replay
#print axioms Truco.VerifiedMenu.source_query_full
#print axioms Truco.SerdeMir.image_checked
#print axioms Truco.SerdeMir.decode
#print axioms Truco.SerdeHexBridge.parseEscape_eq
#print axioms Truco.SerdeInteger.complete_scalar
#print axioms Truco.SerdeDispatch.dispatch_eq
#print axioms Truco.SerdeEnd.acceptsEnd_eq

#print axioms Truco.RustLifecycle.checked_new_hand
#print axioms Truco.RustLifecycle.checked_execute_all
#print axioms Truco.RustHandImport.accepted_command_replay
#print axioms Truco.RustHandImport.checked_from_state
#print axioms Truco.RustHandImport.checked_validate
#print axioms Truco.RustAtomic.source_rejected_action
#print axioms Truco.RustAtomic.strategic_query
#print axioms Truco.RustAtomic.raw_offer_materializes
#print axioms Truco.RustViews.source_view
#print axioms Truco.RustViews.transcript_projection
#print axioms Truco.RustContract.Direct.source
#print axioms Truco.RustContract.Direct.getters
#print axioms Truco.RustContract.Direct.menu_eq
#print axioms Truco.RustContract.Direct.play_eq
#print axioms Truco.RustContract.restore_eq
#print axioms Truco.RustContract.fresh
#print axioms Truco.RustContract.restored
#print axioms Truco.RustSession.session
#print axioms Truco.RustSession.prefix_closed
#print axioms Truco.RustSession.restored_session
#print axioms Truco.RustSession.new_session
#print axioms Truco.RustApi.source_start
#print axioms Truco.RustApi.source_current
example : Truco.RustLifecycle.engineSource = (include_str (Truco.RustInputs.root / "crates/truco-engine/src/engine.rs")) := by rfl
example : Truco.RustLifecycle.matchSource = (include_str (Truco.RustInputs.root / "crates/truco-engine/src/game_match.rs")) := by rfl
example : Truco.RustViews.Source.matchSource = (include_str (Truco.RustInputs.root / "crates/truco-engine/src/game_match.rs")) := by rfl
example : Truco.RustHandImport.validationSource = (include_str (Truco.RustInputs.root / "crates/truco-engine/src/validation.rs")) := by rfl
example : Truco.RustApi.apiSource = (include_str (Truco.RustInputs.root / "crates/truco-engine/src/api.rs")) := by rfl

#print axioms Truco.HelperAudit.seat_encoding
#print axioms Truco.HelperAudit.score
#print axioms Truco.HelperAudit.pending_add
#print axioms Truco.HelperAudit.ladder_index
#print axioms Truco.HelperAudit.code_eq
#print axioms Truco.ValueAudit.action_error
#print axioms Truco.ValueAudit.conversion_error
#print axioms Truco.ImportAudit.Source.checked_direct
#print axioms Truco.ImportAudit.Source.checked_match
#print axioms Truco.ImportAudit.accepted_export_replay
#print axioms Truco.ImportAudit.match_replay
#print axioms Truco.InterfaceAudit.getters_eq
#print axioms Truco.InterfaceAudit.start_returns_hand
#print axioms Truco.InterfaceAudit.Api.session
#print axioms Truco.InterfaceAudit.History.trace_eq
#print axioms Truco.InterfaceAudit.History.hidden_move
#print axioms Truco.MoveAudit.Rules.checked_compare
#print axioms Truco.MoveAudit.Rules.checked_winner
#print axioms Truco.MoveAudit.HandStores.checked_full_step
#print axioms Truco.AuditContract.lossless
#print axioms Truco.AuditContract.literal_move
#print axioms Truco.AuditContract.fresh
#print axioms Truco.AuditContract.restored
example : Truco.MoveAudit.HandStores.validationSource =
    (include_str (Truco.RustInputs.root / "crates/truco-engine/src/validation.rs")) := by rfl
example : Truco.HelperAudit.errorSource = (include_str (Truco.RustInputs.root / "crates/truco-engine/src/error.rs")) := by rfl

#print axioms Truco.ReviewedSession.construct_eq
#print axioms Truco.ReviewedSession.hand_eq
#print axioms Truco.ReviewedSession.seat_eq
#print axioms Truco.ReviewedSession.actions_eq
#print axioms Truco.ReviewedSession.apply_id_eq
#print axioms Truco.ReviewedSession.query_id_eq
#print axioms Truco.ReviewedSession.run_eq
#print axioms Truco.ReviewedSession.restored
#print axioms Truco.ReviewedSession.fresh
#print axioms Truco.ApiCorrespondence.sync_from_active_hand
#print axioms Truco.ApiCorrespondence.source_codes
#print axioms Truco.ApiCorrespondence.error_code
#print axioms Truco.ApiCorrespondence.match_from_state
#print axioms Truco.InputCorrespondence.validate_players_iff
#print axioms Truco.InputCorrespondence.invalid_seats
#print axioms Truco.InputCorrespondence.other_numeric
#print axioms Truco.InputCorrespondence.accepted_opening_from_field
#print axioms Truco.ValidatorCorrespondence.shared_result
#print axioms Truco.ValidatorCorrespondence.finished_result
#print axioms Truco.EngineCorrespondence.numeric_apply_action
#print axioms Truco.EngineCorrespondence.numeric_legal_actions
#print axioms Truco.EngineCorrespondence.numeric_strategic_actions

#print axioms Truco.Resume.resume_reviewed
#print axioms Truco.Resume.resume_reviewed_live
#print axioms Truco.Engine.source_same_menu
#print axioms Truco.Engine.source_same_strategic_menu
#print axioms Truco.SnapshotMenus.sufficient
#print axioms Truco.Engine.source_same_menu_step_status
#print axioms Truco.Engine.hidden_lead_reply
#print axioms Truco.Engine.snapshot_without_last_insufficient

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if !info.isUnsafe && (mod == `TrucoRust || (`Truco).isPrefixOf mod) then
        names := names.push name
  if names.isEmpty then throwError "No Truco declarations to audit"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Disallowed axiom in Truco modules: {ax}"
  logInfo m!"Audited {names.size} safe declarations. Axioms: {s.axioms}"
