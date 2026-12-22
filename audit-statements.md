# Reviewed Lean statements

Theorem types printed by Lean for the function reviews in [engine](audit-engine.md), [inputs](audit-inputs.md) and [API](audit-api.md). Definitions and their Rust interpretation also require review.

## actions.rs

### `is_strategic`

`Truco.RustAtomic.strategic_predicate`

```lean
∀ (a : Truco.Engine.Action), Truco.RustAtomic.strategic a = (a != Truco.Engine.Action.concede)
```

## cards.rs

### `index`

`Truco.VerifiedRules.rank_rule`

```lean
∀ (r : Truco.Rank), Truco.VerifiedRules.sourceAt Truco.VerifiedRules.rankTable ↑r = some ↑r
```

### `next_for_manilha`

`Truco.VerifiedRules.manilha_rule`

```lean
∀ (r : Truco.Rank), Truco.VerifiedRules.sourceAt Truco.VerifiedRules.nextTable ↑r = some ↑(Truco.wild r)
```

### `manilha_strength`

`Truco.VerifiedRules.suit_rule`

```lean
∀ (s : Truco.Suit), Truco.VerifiedRules.sourceAt Truco.VerifiedRules.suitTable ↑s = some ↑s
```

### `is_manilha`

`Truco.HelperAudit.manilha`

```lean
∀ (t : Truco.Rank) (c : Truco.Card), Truco.RustExtracted.isManilha t c = decide (c.rank = Truco.wild t)
```

## state.rs

### `player`

`Truco.ApiCorrespondence.hands_player`

```lean
∀ (cs : Truco.Engine.Hands) (id : Nat),
  Truco.HelperAudit.readHand cs id =
    match Truco.RustLifecycle.inputSeat id with
    | some p => cs p
    | none => []
```

### `award`

`Truco.ApiCorrespondence.score_award`

```lean
∀ (s : Truco.Engine.Scores) (points id : Nat),
  Truco.HelperAudit.award s points id =
    Option.map (fun p => Truco.Engine.replace s p (min 12 (s p + points))) (Truco.RustLifecycle.inputSeat id)
```

## error.rs

### `code`

`Truco.ApiCorrespondence.error_code`

```lean
∀ (f : Truco.ValueAudit.Failure),
  Truco.ApiCorrespondence.rustErrorCode f = Truco.ApiCorrespondence.contractErrorCode f
```

## rules.rs

### `compare_plays`

`Truco.MoveAudit.Rules.checked_compare`

```lean
∀ (t : Truco.Rank) (a b : Truco.Engine.Play),
  Truco.MoveAudit.Rules.checkedCompare t a b = some (Truco.Engine.comparePlays t a b)
```

### `decide_hand_winner`

`Truco.MoveAudit.Rules.checked_winner`

```lean
∀ (first : Truco.Engine.Seat) (rounds : List Truco.Engine.Round),
  rounds.length ≤ 3 →
    Truco.MoveAudit.Rules.checkedWinner first rounds =
      some (Truco.Engine.outcome first (List.map Truco.Engine.Round.winner rounds))
```

### `expected_round_leader`

`Truco.MoveAudit.Rules.checked_expected_leader`

```lean
∀ (h : Truco.Engine.Hand), Truco.MoveAudit.Rules.checkedExpectedLeader h = some h.leader
```

### `first_round_leader`

`Truco.InputCorrespondence.first_leader_field`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.MoveAudit.Rules.checkedFirstLeader h =
    some ((Option.map Truco.Engine.Round.leader h.rounds.head?).getD !h.dealer)
```

### `next_raise_after`

`Truco.InputCorrespondence.next_raise_numeric`

```lean
∀ (value : Nat),
  Truco.RustExtracted.nextRaise value =
    if value = 1 then some 3
    else if value = 3 then some 6 else if value = 6 then some 9 else if value = 9 then some 12 else none
```

### `other_player`

`Truco.InputCorrespondence.other_numeric`

```lean
∀ (p : Nat),
  Truco.EngineMir.invoke Truco.EngineMir.other (Truco.EngineMir.Value.num p) =
    some (Truco.EngineMir.Value.num (if p = 0 then 1 else 0))
```

### `score_triggers_eleven_hand`

`Truco.EngineMir.either_eq`

```lean
∀ (s : Truco.Engine.Scores),
  Truco.EngineMir.invoke Truco.EngineMir.either (Truco.EngineMir.scores s) =
    some (Truco.EngineMir.flag (Truco.Engine.eleven s))
```

### `both_players_on_eleven`

`Truco.EngineMir.both_eq`

```lean
∀ (s : Truco.Engine.Scores),
  Truco.EngineMir.bothCall (Truco.EngineMir.scores s) =
    some (Truco.EngineMir.flag (s true == 11 && s false == 11))
```

### `starting_hand_value`

`Truco.EngineMir.starting_eq`

```lean
∀ (s : Truco.Engine.Scores),
  Truco.EngineMir.invoke Truco.EngineMir.starting (Truco.EngineMir.scores s) =
    some (Truco.EngineMir.Value.num (if s true = 11 ∧ s false = 11 then 3 else 1))
```

### `eleven_hand_decision_player`

`Truco.EngineMir.decision_eq`

```lean
∀ (s : Truco.Engine.Scores),
  Truco.EngineMir.invoke Truco.EngineMir.decision (Truco.EngineMir.scores s) =
    some (Truco.EngineMir.Value.opt (Option.map Truco.EngineMir.seat (Truco.Engine.chooser s)))
```

### `score_winner`

`Truco.EngineMir.winner_eq`

```lean
∀ (s : Truco.Engine.Scores),
  Truco.EngineMir.invoke Truco.EngineMir.winner (Truco.EngineMir.scores s) =
    some (Truco.EngineMir.Value.opt (Option.map Truco.EngineMir.seat (Truco.Engine.champion s)))
```

### `compare_face_up_cards`

`Truco.InputCorrespondence.compare_face_up`

```lean
∀ (t : Truco.Rank) (a b : Truco.Card),
  Truco.MoveAudit.Rules.face t a b = some (Truco.Engine.compareFaces t a b)
```

## validation.rs

### `validate_state`

`Truco.ImportAudit.validate_direct_eq`

```lean
∀ (h : Truco.Engine.Hand) (l : Truco.Engine.Seat) (n : Option Truco.Engine.Seat),
  h.winner = none →
    Truco.ImportAudit.validateDirect h l n =
      Except.map (fun x => ())
        (Truco.Engine.restore { hand := h, leader := l, nextPlayer := n, matchWinner := none })
```

### `validate_exported_normalized_state`

`Truco.VerifiedValidator.validate`

```lean
∀ (h : Truco.Engine.Hand) (l : Truco.Engine.Seat) (n w : Option Truco.Engine.Seat),
  Truco.VerifiedValidator.eval (Truco.VerifiedValidator.exported h l n w) =
    Truco.RustValidator.validateNormalized h l n w
```

### `normalize_state`

`Truco.RustNormalizeExtracted.normalize_eq`

```lean
∀ (e : Truco.Engine.Export),
  Truco.RustNormalizeExtracted.normalize e = Truco.RustExtracted.normalizeTyped e.hand
```

### `player_hand_mut`

`Truco.HelperAudit.select_hand`

```lean
∀ (cs : Truco.Engine.Hands) (p : Truco.Engine.Seat) (cards : List Truco.Engine.Held),
  Truco.HelperAudit.readHand cs (Truco.RustAtomic.rawSeat p) = cs p ∧
    Truco.HelperAudit.writeHand cs cards (Truco.RustAtomic.rawSeat p) = some (Truco.Engine.replace cs p cards)
```

### `validate_normalized_state`

`Truco.ImportAudit.live_validation_eq`

```lean
∀ (h : Truco.Engine.Hand) (l : Truco.Engine.Seat) (n : Option Truco.Engine.Seat),
  h.winner = none → Truco.ImportAudit.liveValidation h l n = Truco.RustValidator.validateNormalized h l n none
```

### `validate_finished_normalized_state`

`Truco.ValidatorCorrespondence.finished_result`

```lean
∀ (h : Truco.Engine.Hand) (l p : Truco.Engine.Seat) (n w : Option Truco.Engine.Seat),
  h.winner = some p →
    Truco.VerifiedValidator.eval (Truco.VerifiedValidator.body Truco.VerifiedValidator.finished h l n w p) =
      Truco.RustValidator.validateNormalized h l n w
```

### `accepted_raisers`

`Truco.RustBiddingEquivalence.accepted`

```lean
∀ (h : Truco.Engine.Hand) (allowed : Bool),
  Truco.RustBiddingExtracted.accepted h allowed = Truco.RustValidator.accepted h allowed
```

### `pending_offers`

`Truco.RustBiddingEquivalence.pending_offers`

```lean
∀ (value : Nat) (last : Option Truco.Engine.Seat) (actor : Truco.Engine.Seat),
  Truco.RustBiddingExtracted.pendingOffers value last actor =
    Truco.RustExtracted.pendingOffers value last actor
```

### `ordinary_turn`

`Truco.InputCorrespondence.ordinary_turn_from_field`

```lean
∀ (h : Truco.Engine.Hand) (leader : Truco.Engine.Seat),
  leader = Truco.RustExtracted.expectedLeader h.dealer h.rounds →
    Truco.RustBiddingExtracted.ordinaryTurn h =
      (Option.map (fun a => Truco.RustExtracted.otherPlayer a.player) h.lead).getD leader
```

### `live_bidding_reachable`

`Truco.RustBiddingEquivalence.live_terms`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.RustBiddingExtracted.live h = true ∧ Truco.RustBiddingEquivalence.priorLiveChecks h ↔
    h.liveTerms = true
```

### `finished_bidding_reachable`

`Truco.RustBiddingEquivalence.finished_terms`

```lean
∀ (h : Truco.Engine.Hand) (w : Truco.Engine.Seat),
  h.score w ≤ 12 →
    Truco.RustValidator.originalWinner h h.rounds = h.verdict →
      (h.stake = Truco.Stake.one → h.last = none) →
        (Truco.RustBiddingExtracted.finished h w = true ↔
          (h.score !w) < 12 ∧ h.stake.points ≤ h.score w ∧ h.finishedHistory w = true)
```

### `validate_state_players`

`Truco.InputCorrespondence.validate_players_iff`

```lean
∀ (x : Truco.RustNormalizeExtracted.Players),
  Truco.RustNormalizeExtracted.validatePlayers x = Except.ok () ↔ Truco.InputCorrespondence.validInputSeats x
```

### `validate_score`

`Truco.Coverage.validate_score`

```lean
∀ (h : Truco.Engine.Hand) (l : Truco.Engine.Seat) (n w : Option Truco.Engine.Seat) (p : Truco.Engine.Seat),
  Truco.VerifiedValidator.eval (Truco.VerifiedValidator.body Truco.VerifiedValidator.score h l n w p) =
    if Truco.Engine.validScores h.score = true then Except.ok ()
    else Except.error Truco.Engine.Error.invalidState
```

### `validate_shared_normalized_state`

`Truco.ValidatorCorrespondence.shared_result`

```lean
∀ (h : Truco.Engine.Hand) (l p : Truco.Engine.Seat) (n w : Option Truco.Engine.Seat),
  Truco.VerifiedValidator.eval (Truco.VerifiedValidator.body Truco.VerifiedValidator.shared h l n w p) =
    if Truco.ValidatorCorrespondence.sharedConditions h then Except.ok ()
    else Except.error Truco.Engine.Error.invalidState
```

### `validate_round_leader_chain`

`Truco.RustBoardExtracted.check_leaders`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.RustBoardExtracted.checkLeaders h = true ↔ Truco.RustValidationExtracted.leaders (!h.dealer) h.rounds
```

### `validate_card_counts`

`Truco.RustBoardExtracted.check_counts`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.RustBoardExtracted.checkCounts h = true ↔
    ∀ (p : Truco.Engine.Seat), Truco.RustValidator.countCheck h p
```

### `all_physical_cards`

`Truco.RustBoardExtracted.cards_eq`

```lean
∀ (h : Truco.Engine.Hand), Truco.RustBoardExtracted.allPhysicalCards h = Truco.RustValidator.physicalCards h
```

### `has_duplicate_physical_cards`

`Truco.RustBoardExtracted.physical_unique`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.RustBoardExtracted.duplicateFaces h = false ↔
    (h.turnup :: List.map Truco.Engine.Held.face (Truco.RustValidator.physicalCards h)).Nodup
```

### `has_duplicate_card_ids`

`Truco.RustBoardExtracted.ids_unique`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.RustBoardExtracted.duplicateIds h = false ↔
    (List.map Truco.Engine.Held.id (Truco.RustValidator.physicalCards h)).Nodup
```

### `is_player`

`Truco.EngineMir.valid_eq`

```lean
∀ (n : Nat),
  Truco.EngineMir.invoke Truco.EngineMir.valid (Truco.EngineMir.Value.num n) =
    some (Truco.EngineMir.flag (n == 0 || n == 1))
```

### `raise_value_reachable_from`

`Truco.RustMatchImport.ladder`

```lean
∀ (a b : Truco.Stake),
  Truco.RustMatchImport.walk b.points Truco.RustExtracted.raiseLadder.length (some a.points) =
    some (decide (a.points ≤ b.points))
```

### `valid_completed_round_history`

`Truco.RustBoardExtracted.completed_round`

```lean
∀ (t : Truco.Rank) (r : Truco.Engine.Round),
  Truco.RustBoardExtracted.roundValid t r = true ↔ Truco.RustValidator.roundContent t r
```

## engine.rs

### `new_hand`

`Truco.RustLifecycle.new_hand_eq`

```lean
∀ (d : Truco.Engine.Seat) (s : Truco.Engine.Scores) (t : Truco.Card) (cs : Truco.Engine.Hands),
  Truco.RustLifecycle.newHand (if d = true then 0 else 1) s t cs =
    Except.map (fun h => (h, Truco.RustTransitionModel.cached h)) (Truco.Engine.newHand d s t cs)
```

### `from_state`

`Truco.ImportAudit.from_direct_eq`

```lean
∀ (h : Truco.Engine.Hand) (l : Truco.Engine.Seat) (n : Option Truco.Engine.Seat),
  h.winner = none →
    Truco.ImportAudit.fromDirect h l n =
      Except.map (fun g => (g, Truco.RustTransitionModel.cached g))
        (Truco.Engine.restore { hand := h, leader := l, nextPlayer := n, matchWinner := none })
```

### `from_exported_state`

`Truco.ImportAudit.from_export_direct_eq`

```lean
∀ (e : Truco.Engine.Export),
  Truco.ImportAudit.fromExportDirect e =
    Except.map (fun h => (h, Truco.RustTransitionModel.cached h)) (Truco.Engine.restore e)
```

### `legal_actions`

`Truco.EngineCorrespondence.numeric_legal_actions`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (id : Nat),
      Truco.EngineCorrespondence.numericMenu h id =
        some
          (match Truco.RustLifecycle.inputSeat id with
          | none => Except.error h.turnError
          | some p => h.query p)
```

### `strategic_legal_actions`

`Truco.EngineCorrespondence.numeric_strategic_actions`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (id : Nat),
      Truco.EngineCorrespondence.numericStrategic h id =
        some
          (match Truco.RustLifecycle.inputSeat id with
          | none => Except.error h.turnError
          | some p => h.query p true)
```

### `current_player`

`Truco.RustContract.Direct.getters`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    let c := Truco.RustTransitionModel.cached h;
    (c.next, c.handWinner, c.matchWinner, c.handWinner.isSome, c.matchWinner.isSome) =
      (h.actor, h.winner, Truco.Engine.champion h.score, h.winner.isSome,
        (Truco.Engine.champion h.score).isSome)
```

### `hand_winner`

`Truco.RustContract.Direct.getters`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    let c := Truco.RustTransitionModel.cached h;
    (c.next, c.handWinner, c.matchWinner, c.handWinner.isSome, c.matchWinner.isSome) =
      (h.actor, h.winner, Truco.Engine.champion h.score, h.winner.isSome,
        (Truco.Engine.champion h.score).isSome)
```

### `match_winner`

`Truco.RustContract.Direct.getters`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    let c := Truco.RustTransitionModel.cached h;
    (c.next, c.handWinner, c.matchWinner, c.handWinner.isSome, c.matchWinner.isSome) =
      (h.actor, h.winner, Truco.Engine.champion h.score, h.winner.isSome,
        (Truco.Engine.champion h.score).isSome)
```

### `is_hand_over`

`Truco.RustContract.Direct.getters`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    let c := Truco.RustTransitionModel.cached h;
    (c.next, c.handWinner, c.matchWinner, c.handWinner.isSome, c.matchWinner.isSome) =
      (h.actor, h.winner, Truco.Engine.champion h.score, h.winner.isSome,
        (Truco.Engine.champion h.score).isSome)
```

### `is_match_over`

`Truco.RustContract.Direct.getters`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    let c := Truco.RustTransitionModel.cached h;
    (c.next, c.handWinner, c.matchWinner, c.handWinner.isSome, c.matchWinner.isSome) =
      (h.actor, h.winner, Truco.Engine.champion h.score, h.winner.isSome,
        (Truco.Engine.champion h.score).isSome)
```

### `legal_actions_for_current_player`

`Truco.RustContract.Direct.menu_eq`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (b : Bool),
      Truco.RustContract.Direct.menuFor h (Truco.RustTransitionModel.cached h) b =
        (Truco.Engine.Game.seated h).queryCurrent b
```

### `strategic_legal_actions_for_current_player`

`Truco.RustContract.Direct.menu_eq`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (b : Bool),
      Truco.RustContract.Direct.menuFor h (Truco.RustTransitionModel.cached h) b =
        (Truco.Engine.Game.seated h).queryCurrent b
```

### `apply_action_for_current_player`

`Truco.RustContract.Direct.play_eq`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (a : Truco.Engine.Action),
      Truco.RustContract.Direct.play h (Truco.RustTransitionModel.cached h) a =
        match h.actor with
        | none => Except.error Truco.Engine.Error.handOver
        | some p => Except.map (fun g => (p, g, Truco.RustTransitionModel.cached g)) (h.step p a)
```

### `apply_action`

`Truco.EngineCorrespondence.numeric_apply_action`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (id : Nat) (a : Truco.Engine.Action),
      Truco.EngineCorrespondence.numericDispatch h id a =
        some
          (match Truco.RustLifecycle.inputSeat id with
          | none => Except.error h.turnError
          | some p => Except.map Truco.MoveAudit.HandStores.expected (h.step p a))
```

### `public_state`

`Truco.RustViews.hand_public`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    Truco.RustViews.rustPublic h (Truco.RustTransitionModel.cached h) =
      Truco.RustViews.publicRecord h.publicView
```

### `public_state_value`

`Truco.EngineCorrespondence.public_state_value`

```lean
∀ {V : Type} (serialize : Truco.RustViews.PublicHand → Option V) (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    (if Truco.EngineCorrespondence.valueBodyChecked✝ = true then
        some
          (Truco.ValueAudit.convert serialize
            (Except.ok (Truco.RustViews.rustPublic h (Truco.RustTransitionModel.cached h))))
      else none) =
      some (Truco.ValueAudit.convert serialize (Except.ok (Truco.RustViews.publicRecord h.publicView)))
```

### `player_view`

`Truco.RustViews.hand_private`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (id : Nat),
      Truco.RustViews.rustPrivate h (Truco.RustTransitionModel.cached h) id = Truco.RustViews.leanPrivate h id
```

### `export_state`

`Truco.EngineCorrespondence.export_state`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    Truco.EngineCorrespondence.rawExport h (Truco.RustTransitionModel.cached h) =
      (Truco.InterfaceAudit.handState h, h.winner, Truco.Engine.champion h.score)
```

### `state`

`Truco.InterfaceAudit.hand_state`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    Truco.InterfaceAudit.rawHand h (Truco.RustTransitionModel.cached h) = Truco.InterfaceAudit.handState h
```

### `ensure_active_turn`

`Truco.EngineCorrespondence.numeric_active_turn`

```lean
∀ (h : Truco.Engine.Hand),
  Truco.Engine.Valid h →
    ∀ (id : Nat),
      Truco.EngineCorrespondence.numericGuard h id =
        match Truco.RustLifecycle.inputSeat id with
        | none => Except.error h.turnError
        | some p => if h.actor = some p then Except.ok () else Except.error h.turnError
```

### `hidden_play_allowed`

`Truco.EngineCorrespondence.hidden_allowed`

```lean
∀ (h : Truco.Engine.Hand),
  Option.map (fun x => Truco.RustPlayExtracted.hidden h)
      (Truco.VerifiedPlay.parseSource Truco.VerifiedDispatch.engineSource) =
    some (decide (h.rounds ≠ []))
```

### `raise_available`

`Truco.VerifiedOffer.raw_fresh_eq`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat),
  h.winner = none → Truco.VerifiedOffer.rawFreshAvailable h p = Truco.RustTransitionModel.raiseAvailable h p
```

### `re_raise_available`

`Truco.VerifiedOffer.raw_counter_eq`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat),
  Truco.VerifiedOffer.rawCounterAvailable h p = Truco.RustTransitionModel.reRaiseAvailable h p
```

### `apply_play`

`Truco.MoveAudit.HandStores.play_caches`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat) (id : String) (down : Bool),
  Truco.Engine.Valid h →
    h.actor = some p →
      Option.map
          (fun pr =>
            Except.map (fun m => (m.hand, Truco.MoveAudit.HandStores.playCaches h m))
              (Truco.VerifiedPlay.eval pr h p id down))
          (Truco.VerifiedPlay.parseSource Truco.VerifiedDispatch.engineSource) =
        some
          (Except.map (fun g => (g, Truco.RustTransitionModel.cached g))
            (h.step p (Truco.Engine.Action.card id down)))
```

### `apply_raise`

`Truco.MoveAudit.HandStores.offer_caches`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat) (to : Nat),
  Truco.Engine.Valid h →
    h.actor = some p →
      Truco.MoveAudit.HandStores.checkedOffer h p to =
        some
          (Except.map (fun g => (g, Truco.RustTransitionModel.cached g))
            (h.step p (Truco.Engine.Action.raiseTo to)))
```

### `apply_accept_raise`

`Truco.VerifiedResponse.accept_raise`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat),
  Truco.Engine.Valid h →
    h.actor = some p →
      Truco.VerifiedResponse.interpret Truco.VerifiedResponse.acceptRaise (Truco.VerifiedResponse.fields h)
          p =
        Except.map Truco.VerifiedResponse.fields (h.step p Truco.Engine.Action.acceptRaise)
```

### `apply_fold`

`Truco.VerifiedResponse.fold_raise`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat),
  Truco.Engine.Valid h →
    h.actor = some p →
      Truco.VerifiedResponse.interpret Truco.VerifiedResponse.foldRaise (Truco.VerifiedResponse.fields h) p =
        Except.map Truco.VerifiedResponse.fields (h.step p Truco.Engine.Action.fold)
```

### `apply_accept_eleven`

`Truco.VerifiedResponse.accept_eleven`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat),
  Truco.Engine.Valid h →
    h.actor = some p →
      Truco.VerifiedResponse.interpret Truco.VerifiedResponse.acceptEleven (Truco.VerifiedResponse.fields h)
          p =
        Except.map Truco.VerifiedResponse.fields (h.step p Truco.Engine.Action.acceptEleven)
```

### `apply_fold_eleven`

`Truco.VerifiedResponse.fold_eleven`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat),
  Truco.Engine.Valid h →
    h.actor = some p →
      Truco.VerifiedResponse.interpret Truco.VerifiedResponse.foldEleven (Truco.VerifiedResponse.fields h) p =
        Except.map Truco.VerifiedResponse.fields (h.step p Truco.Engine.Action.foldEleven)
```

### `apply_concede_hand`

`Truco.VerifiedResponse.concede_hand`

```lean
∀ (h : Truco.Engine.Hand) (p : Truco.Engine.Seat),
  Truco.Engine.Valid h →
    h.actor = some p →
      Truco.VerifiedResponse.interpret Truco.VerifiedResponse.concede (Truco.VerifiedResponse.fields h) p =
        Except.map Truco.VerifiedResponse.fields (h.step p Truco.Engine.Action.concede)
```

### `resolve_round`

`Truco.EngineCorrespondence.resolve_round`

```lean
∀ (h : Truco.Engine.Hand) (a b : Truco.Engine.Play),
  h.phase = Truco.Engine.Phase.play →
    Truco.Engine.consistent h.turnup.rank (!h.dealer) h.rounds = true →
      h.rounds.length < 3 →
        Truco.VerifiedPlay.sourceResolve h (Truco.RustTransitionModel.ordinaryLeader h)
            (Truco.RustTransitionModel.originalLeader h) [a, b] =
          Except.ok
            { hand := h.resolve a b, leader := (h.resolve a b).leader, next := (h.resolve a b).actor,
              matchWinner := Truco.Engine.champion (h.resolve a b).score }
```

### `end_hand`

`Truco.EngineCorrespondence.end_hand`

```lean
∀ (s : Truco.VerifiedResponse.State) (w : Truco.Engine.Seat) (points : Nat),
  Truco.VerifiedResponse.sourceEnd s w points =
    { pendingRaise := none, pendingDecision := none, value := s.value, leader := s.leader, lead := s.lead,
      next := none, winner := some w, score := Truco.Engine.replace s.score w (min 12 (s.score w + points)),
      matchWinner := Truco.Engine.champion (Truco.Engine.replace s.score w (min 12 (s.score w + points))) }
```

### `filter_strategic_actions`

`Truco.EngineCorrespondence.strategic_filter`

```lean
∀ (actions : List Truco.Engine.Action),
  (if Truco.RustAtomic.filterSourceChecked = true then some (List.filter Truco.RustAtomic.strategic actions)
    else none) =
    some (List.filter (fun x => x != Truco.Engine.Action.concede) actions)
```

## game_match.rs

### `from_state`

`Truco.ApiCorrespondence.match_from_state`

```lean
∀ (id : Nat) (s : Truco.Engine.SavedGame),
  Truco.ApiCorrespondence.fromMatchWithDealer id s =
    match Truco.RustLifecycle.inputSeat id with
    | none => Except.error Truco.Engine.Error.invalidState
    | some p =>
      Except.map Truco.RustMatchModel.encode
        (Truco.Engine.loadGame { dealer := p, score := s.score, winner := s.winner, current := s.current })
```

### `new`

`Truco.RustLifecycle.initial_eq`

```lean
∀ (id : Nat) (s : Truco.Engine.Scores),
  Truco.RustLifecycle.initial id s =
    match Truco.RustLifecycle.inputSeat id with
    | none => Except.error Truco.Engine.Error.invalidState
    | some d => Except.map Truco.RustMatchModel.encode (Truco.Engine.newGame d s)
```

### `score`

`Truco.InterfaceAudit.getters_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid → Truco.InterfaceAudit.getters (Truco.RustMatchModel.encode g) = Truco.InterfaceAudit.specGetters g
```

### `winner`

`Truco.InterfaceAudit.getters_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid → Truco.InterfaceAudit.getters (Truco.RustMatchModel.encode g) = Truco.InterfaceAudit.specGetters g
```

### `current_hand`

`Truco.ApiCorrespondence.current_hand`

```lean
∀ (g : Truco.Engine.Game),
  g.valid →
    (Truco.RustMatchModel.encode g).current =
      Option.map
        (fun h =>
          (h,
            { next := h.actor, leader := h.leader, first := !h.dealer, handWinner := h.winner,
              matchWinner := Truco.Engine.champion h.score }))
        g.hand
```

### `dealer_for_next_hand`

`Truco.InterfaceAudit.getters_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid → Truco.InterfaceAudit.getters (Truco.RustMatchModel.encode g) = Truco.InterfaceAudit.specGetters g
```

### `start_hand`

`Truco.InterfaceAudit.start_native_eq`

```lean
∀ (g : Truco.Engine.Game) (t : Truco.Card) (cs : Truco.Engine.Hands),
  Truco.InterfaceAudit.startNative (Truco.RustMatchModel.encode g) t cs =
    Except.map Truco.RustSession.liftPair (Truco.InterfaceAudit.specStartNative g t cs)
```

### `current_player`

`Truco.ApiCorrespondence.current_player`

```lean
∀ (g : Truco.Engine.Game),
  g.valid → Truco.ApiCorrespondence.currentPlayerOption (Truco.RustMatchModel.encode g) = g.actor
```

### `public_view`

`Truco.RustViews.match_public`

```lean
∀ (g : Truco.Engine.Game),
  g.valid → Truco.RustViews.rustMatchPublic (Truco.RustMatchModel.encode g) = Truco.RustViews.matchRecord g
```

### `player_view`

`Truco.RustViews.match_private`

```lean
∀ (g : Truco.Engine.Game),
  g.valid →
    ∀ (id : Nat),
      Truco.RustViews.rustMatchPrivate (Truco.RustMatchModel.encode g) id =
        Except.map Truco.RustViews.repackagePrivate (g.playerViewFor id)
```

### `export_state`

`Truco.RustViews.match_export`

```lean
∀ (g : Truco.Engine.Game), g.valid → Truco.RustViews.rustMatchExport (Truco.RustMatchModel.encode g) = g.save
```

### `legal_actions_for_current_player`

`Truco.RustMatchEquivalence.match_query_current`

```lean
∀ (x : Truco.Engine.Game) (b : Bool),
  x.valid → Truco.RustMatchModel.queryCurrent (Truco.RustMatchModel.encode x) b = x.queryCurrent b
```

### `strategic_legal_actions_for_current_player`

`Truco.RustMatchEquivalence.match_query_current`

```lean
∀ (x : Truco.Engine.Game) (b : Bool),
  x.valid → Truco.RustMatchModel.queryCurrent (Truco.RustMatchModel.encode x) b = x.queryCurrent b
```

### `apply_action_for_current_player`

`Truco.RustMatchEquivalence.match_step_current`

```lean
∀ (x : Truco.Engine.Game) (a : Truco.Engine.Action),
  x.valid →
    Truco.RustMatchModel.stepCurrent (Truco.RustMatchModel.encode x) a =
      Except.map
        (fun x =>
          match x with
          | (p, y) => (p, Truco.RustMatchModel.encode y))
        (x.stepCurrent a)
```

### `legal_actions`

`Truco.RustSession.query_eq`

```lean
∀ (x : Truco.Engine.Game),
  x.valid →
    ∀ (id : Nat) (b : Bool),
      Truco.RustSession.rustQuery (Truco.RustMatchModel.encode x) id b = Truco.RustSession.queryFor x id b
```

### `strategic_legal_actions`

`Truco.RustSession.query_eq`

```lean
∀ (x : Truco.Engine.Game),
  x.valid →
    ∀ (id : Nat) (b : Bool),
      Truco.RustSession.rustQuery (Truco.RustMatchModel.encode x) id b = Truco.RustSession.queryFor x id b
```

### `apply_action`

`Truco.RustMatchModel.numeric_action`

```lean
∀ (x : Truco.Engine.Game) (id : Nat) (a : Truco.Engine.Action),
  x.valid →
    Truco.RustMatchModel.stepFor (Truco.RustMatchModel.encode x) id a =
      Except.map Truco.RustMatchModel.encode (x.stepFor id a)
```

### `active_hand`

`Truco.ApiCorrespondence.active_hand`

```lean
∀ (g : Truco.Engine.Game),
  Truco.ApiCorrespondence.activeHand (Truco.RustMatchModel.encode g) =
    match g.hand with
    | none => Except.error Truco.Engine.Error.noHand
    | some h => Except.ok (h, Truco.RustTransitionModel.cached h)
```

### `active_hand_mut`

`Truco.ApiCorrespondence.active_hand`

```lean
∀ (g : Truco.Engine.Game),
  Truco.ApiCorrespondence.activeHand (Truco.RustMatchModel.encode g) =
    match g.hand with
    | none => Except.error Truco.Engine.Error.noHand
    | some h => Except.ok (h, Truco.RustTransitionModel.cached h)
```

### `sync_from_active_hand`

`Truco.ApiCorrespondence.sync_from_active_hand`

```lean
∀ (x : Truco.RustMatchModel.State),
  Truco.RustLifecycle.synchronize x =
    match x.current with
    | none => x
    | some (h, c) =>
      { nextDealer := if c.handWinner.isSome = true then !h.dealer else x.nextDealer, score := h.score,
        current := x.current, winner := c.matchWinner }
```

## api.rs

### `new`

`Truco.RustApi.new_eq`

```lean
∀ (id : Nat) (s : Truco.Engine.Scores),
  Truco.RustApi.new id s = Except.map Truco.RustMatchModel.encode (Truco.RustSession.newFor id s)
```

### `from_state`

`Truco.ApiCorrespondence.api_from_state`

```lean
∀ (s : Truco.Engine.SavedGame),
  Truco.RustApi.fromState s = Truco.ImportAudit.fromMatchDirect s ∧
    Truco.RustApi.fromState s = Except.map Truco.RustMatchModel.encode (Truco.Engine.loadGame s)
```

### `public_view`

`Truco.RustApi.public_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid → Truco.RustApi.publicView (Truco.RustMatchModel.encode g) = Truco.RustViews.matchRecord g
```

### `export_state`

`Truco.RustApi.export_eq`

```lean
∀ (g : Truco.Engine.Game), g.valid → Truco.RustApi.exportState (Truco.RustMatchModel.encode g) = g.save
```

### `export_state_value`

`Truco.ValueAudit.export_value`

```lean
∀ {V E : Type} (serialize : Truco.Engine.SavedGame → Except E V) (g : Truco.Engine.Game),
  g.valid → serialize (Truco.RustApi.exportState (Truco.RustMatchModel.encode g)) = serialize g.save
```

### `start_hand`

`Truco.RustApi.start_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid →
    ∀ (t : Truco.Card) (cs : Truco.Engine.Hands),
      Truco.RustApi.startHand (Truco.RustMatchModel.encode g) t cs =
        Except.map Truco.RustSession.liftPair (Truco.RustApi.startSpec g t cs)
```

### `legal_actions_for_current_player`

`Truco.RustApi.legal_current_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid → Truco.RustApi.legalCurrent (Truco.RustMatchModel.encode g) = g.queryCurrent
```

### `legal_actions_for_current_player_value`

`Truco.ValueAudit.menu_value`

```lean
∀ {V : Type} (serialize : List Truco.Engine.Action → Option V) (g : Truco.Engine.Game),
  g.valid →
    Truco.ValueAudit.convert serialize (Truco.RustApi.legalCurrent (Truco.RustMatchModel.encode g)) =
      Truco.ValueAudit.convert serialize g.queryCurrent
```

### `player_view`

`Truco.RustApi.player_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid →
    ∀ (id : Nat),
      Truco.RustApi.playerView (Truco.RustMatchModel.encode g) id =
        Except.map Truco.RustViews.repackagePrivate (g.playerViewFor id)
```

### `player_view_value`

`Truco.ValueAudit.player_value`

```lean
∀ {V : Type} (serialize : Truco.RustViews.PrivateMatch → Option V) (g : Truco.Engine.Game),
  g.valid →
    ∀ (id : Nat),
      Truco.ValueAudit.convert serialize (Truco.RustApi.playerView (Truco.RustMatchModel.encode g) id) =
        Truco.ValueAudit.convert serialize (Except.map Truco.RustViews.repackagePrivate (g.playerViewFor id))
```

### `apply_action_for_current_player`

`Truco.RustApi.current_eq`

```lean
∀ (g : Truco.Engine.Game),
  g.valid →
    ∀ (a : Truco.Engine.Action),
      Truco.RustApi.applyCurrent (Truco.RustMatchModel.encode g) a =
        Except.map Truco.RustSession.liftPair (Truco.RustApi.currentSpec g a)
```

### `apply_action_for_current_player_value`

`Truco.ValueAudit.action_value`

```lean
∀ {V : Type} (serialize : Truco.RustApi.ActionResult → Option V) (g : Truco.Engine.Game),
  g.valid →
    ∀ (a : Truco.Engine.Action),
      Truco.ValueAudit.applyValue serialize (Truco.RustMatchModel.encode g) a =
        (Truco.ValueAudit.convert serialize (Truco.RustApi.commit g (Truco.RustApi.currentSpec g a)).fst,
          Truco.RustMatchModel.encode (Truco.RustApi.commit g (Truco.RustApi.currentSpec g a)).snd)
```
