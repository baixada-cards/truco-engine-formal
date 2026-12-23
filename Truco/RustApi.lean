import TrucoRust
import Truco.RustSession

/-! Typed ApiMatch wrappers. The inner Match's updated state and the returned
snapshot are both observed after a successful mutation. JSON conversion
methods rely on the external serialization boundary. -/
namespace Truco.RustApi
open Engine RustMatchModel RustViews

abbrev ActionResult := Seat × PublicMatch

def new (id : Nat) (s : Scores) := RustLifecycle.initial id s
noncomputable def fromState (s : SavedGame) := RustSession.load s
def publicView (x : State) := rustMatchPublic x
def exportState (x : State) := rustMatchExport x
def playerView (x : State) (id : Nat) := rustMatchPrivate x id
def legalCurrent (x : State) := queryCurrent x false

noncomputable def startHand (x : State) (t : Card) (cs : Hands) :
    Except Error (PublicMatch × State) :=
  (RustLifecycle.start x t cs).map fun y => (publicView y,y)

def applyCurrent (x : State) (a : Action) : Except Error (ActionResult × State) :=
  (stepCurrent x a).map fun (p,y) => ((p,publicView y),y)

def startSpec (g : Game) (t : Card) (cs : Hands) :
    Except Error (PublicMatch × Game) :=
  (g.start t cs).map fun y => (matchRecord y,y)

def currentSpec (g : Game) (a : Action) :
    Except Error (ActionResult × Game) :=
  (g.stepCurrent a).map fun (p,y) => ((p,matchRecord y),y)

theorem new_eq (id : Nat) (s : Scores) :
    new id s = (RustSession.newFor id s).map encode :=
  RustSession.initial_eq id s

theorem from_state_eq (s : SavedGame) :
    fromState s = (loadGame s).map encode := RustSession.load_eq s

theorem public_eq (g : Game) (v : g.valid) :
    publicView (encode g) = matchRecord g := match_public g v

theorem export_eq (g : Game) (v : g.valid) :
    exportState (encode g) = g.save := match_export g v

theorem player_eq (g : Game) (v : g.valid) (id : Nat) :
    playerView (encode g) id = (g.playerViewFor id).map repackagePrivate :=
  match_private g v id

theorem legal_current_eq (g : Game) (v : g.valid) :
    legalCurrent (encode g) = g.queryCurrent false :=
  RustMatchEquivalence.match_query_current g false v

theorem start_eq (g : Game) (v : g.valid) (t : Card) (cs : Hands) :
    startHand (encode g) t cs = (startSpec g t cs).map RustSession.liftPair := by
  unfold startHand startSpec publicView
  rw [RustLifecycle.start_eq]
  cases e : g.start t cs with
  | error => rfl
  | ok y =>
    have vy := (match_progress v (.start e)).1
    simp [Except.map,match_public y vy,RustSession.liftPair]

theorem current_eq (g : Game) (v : g.valid) (a : Action) :
    applyCurrent (encode g) a = (currentSpec g a).map RustSession.liftPair := by
  unfold applyCurrent currentSpec publicView
  rw [RustMatchEquivalence.match_step_current g a v]
  cases e : g.stepCurrent a with
  | error => rfl
  | ok py =>
    obtain ⟨p,y⟩ := py
    have vy := (match_progress v (.act (current_action.mp e).2)).1
    simp [Except.map,match_public y vy,RustSession.liftPair]

/-- Committing a typed API operation retains the prior inner Match on error. -/
def commit {α β : Type} (x : β) : Except Error (α × β) → (Except Error α × β)
  | .error e => (.error e,x)
  | .ok (reply,y) => (.ok reply,y)

theorem commit_eq {α : Type} (g : Game) (r : Except Error (α × Game)) :
    commit (encode g) (r.map RustSession.liftPair) =
    RustSession.liftPair (commit g r) := by
  cases r with
  | error => rfl
  | ok pair => cases pair; rfl

theorem start_call (g : Game) (v : g.valid) (t : Card) (cs : Hands) :
    commit (encode g) (startHand (encode g) t cs) =
    RustSession.liftPair (commit g (startSpec g t cs)) := by
  rw [start_eq g v,commit_eq]

theorem current_call (g : Game) (v : g.valid) (a : Action) :
    commit (encode g) (applyCurrent (encode g) a) =
    RustSession.liftPair (commit g (currentSpec g a)) := by
  rw [current_eq g v,commit_eq]

/- The full wrapper module is a source witness. The meanings of Result
propagation, method calls, and Rust assignment are those above.
JSON serialization is still an external operation. -/
def apiSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/api.rs")
def apiWitness : String := r#"use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::{
    Action, EngineError, Hands, Match, MatchSnapshot, MatchState, Player, PlayerMatchView, Score,
    Turnup,
};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MatchConfig {
    pub starting_dealer: Player,
    pub score: Score,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HandStart {
    pub turnup: Turnup,
    pub hands: Hands,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionResult {
    pub acted_by: Player,
    pub snapshot: MatchSnapshot,
}

#[derive(Debug, Clone)]
pub struct ApiMatch {
    inner: Match,
}

impl ApiMatch {
    pub fn new(config: MatchConfig) -> Result<Self, EngineError> {
        let inner = Match::new(config.starting_dealer, config.score)?;
        Ok(Self { inner })
    }

    pub fn from_state(state: MatchState) -> Result<Self, EngineError> {
        let inner = Match::from_state(state)?;
        Ok(Self { inner })
    }

    pub fn public_view(&self) -> MatchSnapshot {
        self.inner.public_view()
    }

    pub fn export_state(&self) -> MatchState {
        self.inner.export_state()
    }

    pub fn export_state_value(&self) -> serde_json::Result<Value> {
        serde_json::to_value(self.export_state())
    }

    pub fn start_hand(&mut self, hand: HandStart) -> Result<MatchSnapshot, EngineError> {
        self.inner.start_hand(hand.turnup, hand.hands)?;
        Ok(self.public_view())
    }

    pub fn legal_actions_for_current_player(&self) -> Result<Vec<Action>, EngineError> {
        self.inner.legal_actions_for_current_player()
    }

    pub fn legal_actions_for_current_player_value(&self) -> Result<Value, EngineError> {
        let actions = self.legal_actions_for_current_player()?;
        serde_json::to_value(actions).map_err(|_| EngineError::SerializationFailed)
    }

    pub fn player_view(&self, player: Player) -> Result<PlayerMatchView, EngineError> {
        self.inner.player_view(player)
    }

    pub fn player_view_value(&self, player: Player) -> Result<Value, EngineError> {
        let view = self.player_view(player)?;
        serde_json::to_value(view).map_err(|_| EngineError::SerializationFailed)
    }

    pub fn apply_action_for_current_player(
        &mut self,
        action: &Action,
    ) -> Result<ActionResult, EngineError> {
        let acted_by = self.inner.apply_action_for_current_player(action)?;
        Ok(ActionResult {
            acted_by,
            snapshot: self.public_view(),
        })
    }

    pub fn apply_action_for_current_player_value(
        &mut self,
        action: &Action,
    ) -> Result<Value, EngineError> {
        let result = self.apply_action_for_current_player(action)?;
        serde_json::to_value(result).map_err(|_| EngineError::SerializationFailed)
    }
}
"#

theorem api_source : apiSource = apiWitness := rfl

noncomputable def checkedStart (source : String) (x : State) (t : Card) (cs : Hands) :
    Option (Except Error (PublicMatch × State)) :=
  if source = apiWitness then some (startHand x t cs) else none

def checkedCurrent (source : String) (x : State) (a : Action) :
    Option (Except Error (ActionResult × State)) :=
  if source = apiWitness then some (applyCurrent x a) else none

theorem source_start (g : Game) (v : g.valid) (t : Card) (cs : Hands) :
    checkedStart apiSource (encode g) t cs =
      some ((startSpec g t cs).map RustSession.liftPair) := by
  simp [checkedStart,api_source,start_eq g v]

theorem source_current (g : Game) (v : g.valid) (a : Action) :
    checkedCurrent apiSource (encode g) a =
      some ((currentSpec g a).map RustSession.liftPair) := by
  simp [checkedCurrent,api_source,current_eq g v]

end Truco.RustApi
