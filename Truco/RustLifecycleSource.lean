import TrucoRust
import Truco.RustLifecycle

/-! Exact method witnesses for the hand constructor and match lifecycle in the
review engine and original published engine. The bodies are deliberately
checked in full. The typed semantic interpretation in RustLifecycle is a
reviewed translation of these restricted idioms. Rust borrow semantics,
allocation, and the lowering of option/result library calls are trusted.

The baseline methods lack the review's constructor checks. Equivalence of
the stricter constructor therefore requires the review witnesses. -/
namespace Truco.RustLifecycle
open Engine RustTransitionModel
open Truco.VerifiedPlay (MethodWitness)

def engineSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/engine.rs")
def matchSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/game_match.rs")

def reviewEngineNewHand : MethodWitness :=
  ⟨1021, "\n    pub fn new_hand(\n        dealer: Player,\n        score: Score,\n        turnup: Turnup,\n        hands: Hands,\n    ) -> Result<Self, EngineError> {\n",
    "        let leader = other_player(dealer);\n        let hand_value = starting_hand_value(&score);\n        let pending_decision = eleven_hand_decision_player(&score).map(|player| PendingDecision {\n            kind: PendingDecisionKind::MaoDeOnze,\n            player,\n        });\n        let next_player = pending_decision\n            .as_ref()\n            .map(|decision| decision.player)\n            .unwrap_or(leader);\n\n        Self::from_state(GameState {\n            dealer,\n            next_player: Some(next_player),\n            score,\n            hand_value,\n            turnup,\n            hands,\n            completed_rounds: SmallVec::new(),\n            current_round: CurrentRound {\n                leader,\n                plays: SmallVec::new(),\n            },\n            last_raised_by: None,\n            pending_raise: None,\n            pending_decision,\n        })"⟩

def reviewEngineFromState : MethodWitness :=
  ⟨2505, "\n    pub fn from_state(state: GameState) -> Result<Self, EngineError> {\n",
    "        let state = normalize_state(state)?;\n        validate_normalized_state(&state)?;\n        let first_round_leader = first_round_leader(state.dealer, &state.completed_rounds);\n        Ok(Self {\n            state,\n            hand_winner: None,\n            match_winner: None,\n            first_round_leader,\n        })"⟩

def reviewMatchNew : MethodWitness :=
  ⟨2015, "\n    pub fn new(starting_dealer: Player, score: Score) -> Result<Self, EngineError> {\n",
    "        validate_score(&score)?;\n        if !matches!(starting_dealer, 0 | 1) {\n            return Err(EngineError::InvalidInitialState);\n        }\n\n        Ok(Self {\n            next_dealer: starting_dealer,\n            winner: score_winner(&score),\n            score,\n            current_hand: None,\n        })"⟩

def reviewMatchStartHand : MethodWitness :=
  ⟨2732, "\n    pub fn start_hand(&mut self, turnup: Turnup, hands: Hands) -> Result<&Engine, EngineError> {\n",
    "        if self.winner.is_some() {\n            return Err(EngineError::MatchAlreadyDecided);\n        }\n        if self\n            .current_hand\n            .as_ref()\n            .is_some_and(|hand| !hand.is_hand_over())\n        {\n            return Err(EngineError::HandStillInProgress);\n        }\n\n        let hand = Engine::new_hand(self.next_dealer, self.score.clone(), turnup, hands)?;\n        Ok(self.current_hand.insert(hand))"⟩

def reviewMatchApplyAction : MethodWitness :=
  ⟨5851, "\n    pub fn apply_action(&mut self, player: Player, action: &Action) -> Result<(), EngineError> {\n",
    "        self.active_hand_mut()?.apply_action(player, action)?;\n        self.sync_from_active_hand();\n        Ok(())"⟩

def reviewMatchApplyActionForCurrentPlayer : MethodWitness :=
  ⟨5243, "\n    pub fn apply_action_for_current_player(\n        &mut self,\n        action: &Action,\n    ) -> Result<Player, EngineError> {\n",
    "        let acted = self\n            .active_hand_mut()?\n            .apply_action_for_current_player(action)?;\n        self.sync_from_active_hand();\n        Ok(acted)"⟩

def reviewMatchActiveHand : MethodWitness :=
  ⟨6071, "\n    fn active_hand(&self) -> Result<&Engine, EngineError> {\n",
    "        self.current_hand.as_ref().ok_or(EngineError::NoActiveHand)"⟩

def reviewMatchActiveHandMut : MethodWitness :=
  ⟨6206, "\n    fn active_hand_mut(&mut self) -> Result<&mut Engine, EngineError> {\n",
    "        self.current_hand.as_mut().ok_or(EngineError::NoActiveHand)"⟩

def reviewMatchSyncFromActiveHand : MethodWitness :=
  ⟨6353, "\n    fn sync_from_active_hand(&mut self) {\n",
    "        let Some(hand) = &self.current_hand else {\n            return;\n        };\n\n        self.score = hand.state().score.clone();\n        self.winner = hand.match_winner();\n\n        if hand.is_hand_over() {\n            self.next_dealer = other_player(hand.state().dealer);\n        }"⟩

def baselineEngineNewHand : MethodWitness :=
  ⟨1009, "\n    pub fn new_hand(\n        dealer: Player,\n        score: Score,\n        turnup: Turnup,\n        hands: Hands,\n    ) -> Result<Self, EngineError> {\n",
    "        let leader = other_player(dealer);\n        let hand_value = starting_hand_value(&score);\n        let pending_decision = eleven_hand_decision_player(&score).map(|player| PendingDecision {\n            kind: PendingDecisionKind::MaoDeOnze,\n            player,\n        });\n        let next_player = pending_decision\n            .as_ref()\n            .map(|decision| decision.player)\n            .unwrap_or(leader);\n\n        Self::from_state(GameState {\n            dealer,\n            next_player: Some(next_player),\n            score,\n            hand_value,\n            turnup,\n            hands,\n            completed_rounds: SmallVec::new(),\n            current_round: CurrentRound {\n                leader,\n                plays: SmallVec::new(),\n            },\n            last_raised_by: None,\n            pending_raise: None,\n            pending_decision,\n        })"⟩

def baselineEngineFromState : MethodWitness :=
  ⟨2493, "\n    pub fn from_state(state: GameState) -> Result<Self, EngineError> {\n",
    "        let state = normalize_state(state);\n        validate_normalized_state(&state)?;\n        let first_round_leader = first_round_leader(state.dealer, &state.completed_rounds);\n        Ok(Self {\n            state,\n            hand_winner: None,\n            match_winner: None,\n            first_round_leader,\n        })"⟩

def baselineMatchNew : MethodWitness :=
  ⟨1944, "\n    pub fn new(starting_dealer: Player, score: Score) -> Result<Self, EngineError> {\n",
    "        if !matches!(starting_dealer, 0 | 1) {\n            return Err(EngineError::InvalidInitialState);\n        }\n\n        Ok(Self {\n            next_dealer: starting_dealer,\n            winner: score_winner(&score),\n            score,\n            current_hand: None,\n        })"⟩

def baselineMatchStartHand : MethodWitness :=
  ⟨2628, "\n    pub fn start_hand(&mut self, turnup: Turnup, hands: Hands) -> Result<&Engine, EngineError> {\n",
    "        if self.winner.is_some() {\n            return Err(EngineError::MatchAlreadyDecided);\n        }\n        if self\n            .current_hand\n            .as_ref()\n            .is_some_and(|hand| !hand.is_hand_over())\n        {\n            return Err(EngineError::HandStillInProgress);\n        }\n\n        let hand = Engine::new_hand(self.next_dealer, self.score.clone(), turnup, hands)?;\n        Ok(self.current_hand.insert(hand))"⟩

def baselineMatchApplyAction : MethodWitness :=
  ⟨5747, "\n    pub fn apply_action(&mut self, player: Player, action: &Action) -> Result<(), EngineError> {\n",
    "        self.active_hand_mut()?.apply_action(player, action)?;\n        self.sync_from_active_hand();\n        Ok(())"⟩

def baselineMatchApplyActionForCurrentPlayer : MethodWitness :=
  ⟨5139, "\n    pub fn apply_action_for_current_player(\n        &mut self,\n        action: &Action,\n    ) -> Result<Player, EngineError> {\n",
    "        let acted = self\n            .active_hand_mut()?\n            .apply_action_for_current_player(action)?;\n        self.sync_from_active_hand();\n        Ok(acted)"⟩

def baselineMatchActiveHand : MethodWitness :=
  ⟨5967, "\n    fn active_hand(&self) -> Result<&Engine, EngineError> {\n",
    "        self.current_hand.as_ref().ok_or(EngineError::NoActiveHand)"⟩

def baselineMatchActiveHandMut : MethodWitness :=
  ⟨6102, "\n    fn active_hand_mut(&mut self) -> Result<&mut Engine, EngineError> {\n",
    "        self.current_hand.as_mut().ok_or(EngineError::NoActiveHand)"⟩

def baselineMatchSyncFromActiveHand : MethodWitness :=
  ⟨6249, "\n    fn sync_from_active_hand(&mut self) {\n",
    "        let Some(hand) = &self.current_hand else {\n            return;\n        };\n\n        self.score = hand.state().score.clone();\n        self.winner = hand.match_winner();\n\n        if hand.is_hand_over() {\n            self.next_dealer = other_player(hand.state().dealer);\n        }"⟩

def reviewMatches (engine gameMatch : String) : Prop :=
  reviewEngineNewHand.matches engine ∧
  reviewEngineFromState.matches engine ∧
  reviewMatchNew.matches gameMatch ∧
  reviewMatchStartHand.matches gameMatch ∧
  reviewMatchApplyAction.matches gameMatch ∧
  reviewMatchApplyActionForCurrentPlayer.matches gameMatch ∧
  reviewMatchActiveHand.matches gameMatch ∧
  reviewMatchActiveHandMut.matches gameMatch ∧
  reviewMatchSyncFromActiveHand.matches gameMatch

instance (engine gameMatch : String) : Decidable (reviewMatches engine gameMatch) := by
  unfold reviewMatches
  infer_instance

def baselineMatches (engine gameMatch : String) : Prop :=
  baselineEngineNewHand.matches engine ∧
  baselineEngineFromState.matches engine ∧
  baselineMatchNew.matches gameMatch ∧
  baselineMatchStartHand.matches gameMatch ∧
  baselineMatchApplyAction.matches gameMatch ∧
  baselineMatchApplyActionForCurrentPlayer.matches gameMatch ∧
  baselineMatchActiveHand.matches gameMatch ∧
  baselineMatchActiveHandMut.matches gameMatch ∧
  baselineMatchSyncFromActiveHand.matches gameMatch

instance (engine gameMatch : String) : Decidable (baselineMatches engine gameMatch) := by
  unfold baselineMatches
  infer_instance


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem source_supported :
    reviewMatches engineSource matchSource ∨ baselineMatches engineSource matchSource := by decide

/-- The guard deliberately has no execution on the earlier published
constructor (which accepted additional invalid score configurations). -/
noncomputable def checkedNewHand (engine gameMatch : String) (dealer : Nat)
    (s : Scores) (t : Card) (cs : Hands) : Option (Except Error (Hand × Caches)) :=
  if reviewMatches engine gameMatch then some (newHand dealer s t cs) else none

theorem checked_new_hand (engine gameMatch : String) (linked : reviewMatches engine gameMatch)
    (d : Seat) (s : Scores) (t : Card) (cs : Hands) :
    checkedNewHand engine gameMatch (if d then 0 else 1) s t cs =
      some ((Engine.newHand d s t cs).map (fun h => (h,cached h))) := by
  simp [checkedNewHand,linked,new_hand_eq]

noncomputable def checkedStart (engine gameMatch : String) (x : RustMatchModel.State)
    (t : Card) (cs : Hands) : Option (Except Error RustMatchModel.State) :=
  if reviewMatches engine gameMatch then some (start x t cs) else none

theorem checked_start (engine gameMatch : String) (linked : reviewMatches engine gameMatch)
    (x : Game) (t : Card) (cs : Hands) :
    checkedStart engine gameMatch (RustMatchModel.encode x) t cs =
      some ((x.start t cs).map RustMatchModel.encode) := by
  simp [checkedStart,linked,start_eq]

def checkedInitial (engine gameMatch : String) (id : Nat) (s : Scores) :
    Option (Except Error RustMatchModel.State) :=
  if reviewMatches engine gameMatch then some (initial id s) else none

theorem checked_initial (engine gameMatch : String) (linked : reviewMatches engine gameMatch)
    (id : Nat) (s : Scores) :
    checkedInitial engine gameMatch id s = some
      (match inputSeat id with
      | none => .error .invalidState
      | some d => (newGame d s).map RustMatchModel.encode) := by
  simp [checkedInitial,linked,initial_eq]
  cases inputSeat id <;> rfl

noncomputable def checkedExecuteAll (engine gameMatch : String) (x : RustMatchModel.State)
    (commands : List Command) : Option (Except Error RustMatchModel.State) :=
  if reviewMatches engine gameMatch then some (executeAll x commands) else none

theorem checked_execute_all (engine gameMatch : String) (linked : reviewMatches engine gameMatch)
    (x : Game) (commands : List Command) (valid : x.valid) :
    checkedExecuteAll engine gameMatch (RustMatchModel.encode x) commands =
      some ((Engine.replay x commands).map RustMatchModel.encode) := by
  simp [checkedExecuteAll,linked,execute_all_eq _ _ valid]

end Truco.RustLifecycle
