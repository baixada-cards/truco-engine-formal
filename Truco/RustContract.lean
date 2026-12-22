import Truco.RustSession
import Truco.RustPipeline
import Truco.RustAtomic
import Truco.RustActionContract

/-! Typed engine contract. The source-linked loader includes normalization,
validation and the outer match checks. All traces include rejected calls. -/
namespace Truco.RustContract
open Engine RustMatchModel RustSession

noncomputable def restoreMatch (s : SavedGame) :=
  (RustMatchImport.fromState (RustMatchImport.fromExport RustPipeline.hand) s).map withCaches

theorem restore_eq (s : SavedGame) : restoreMatch s = (loadGame s).map encode := by
  unfold restoreMatch
  rw [funext RustPipeline.hand_eq, funext RustMatchImport.from_export_eq,
    RustMatchImport.from_state_eq]
  exact RustSession.load_eq s

/-- The relation includes the current state, so the empty trace is covered. -/
def Corresponds (x : State) (g : Game) : Prop :=
  x = encode g ∧ g.valid ∧
  (∀ r, commit x (rust x r) = liftPair (commit g (spec g r))) ∧
  (∀ p b, query x p b = g.query p b) ∧
  (∀ p a, step x p a = (g.step p a).map encode) ∧
  (∀ h, g = .seated h → ∀ p a,
    (∀ k, RustDispatch.dispatch h p a = .ok k ↔ h.actor = some p ∧ Move h p a k) ∧
    ((∃ xs, RustMenus.legal h p = .ok xs ∧ a ∈ xs) ↔
      ∃ k, RustDispatch.dispatch h p a = .ok k) ∧
    (∀ e, h.step p a = .error e →
      RustAtomic.checkedRunAction h p a = some (RustAtomic.original h,.error e)))

theorem corresponds (g : Game) (v : g.valid) : Corresponds (encode g) g := by
  refine ⟨rfl,v,fun r => (call_eq g v r).1,
    fun p b => RustMatchEquivalence.match_query g p b v,
    fun p a => RustMatchEquivalence.match_step g p a v,?_⟩
  rintro h rfl p a
  exact ⟨fun _ => RustActionContract.dispatch_move v, RustActionContract.listed_iff p a v,
    RustAtomic.source_rejected_action h p a v⟩

def AllSessions (x : State) (g : Game) : Prop :=
  Corresponds x g ∧ ∀ cs, trace rust x cs = (trace spec g cs).map liftPair ∧
    ∀ f ∈ trace rust x cs, ∃ y, Corresponds f.2 y

theorem all_sessions (g : Game) (v : g.valid) : AllSessions (encode g) g := by
  refine ⟨corresponds g v,fun cs => ⟨(session g v cs).1,?_⟩⟩
  intro f mem
  obtain ⟨y,vy,eq,_⟩ := prefix_closed g v cs f mem
  rw [eq]
  exact ⟨y,corresponds y vy⟩

theorem fresh {id : Nat} {s : Scores} {x : State} (ok : RustLifecycle.initial id s = .ok x) :
    ∃ g, newFor id s = .ok g ∧ AllSessions x g := by
  rw [initial_eq] at ok
  cases e : newFor id s with
  | error => simp [e,Except.map] at ok
  | ok g =>
    simp [e,Except.map] at ok
    subst x
    exact ⟨g,rfl,all_sessions g (initial_valid e)⟩

theorem restored {s : SavedGame} {x : State} (ok : restoreMatch s = .ok x) :
    ∃ g, loadGame s = .ok g ∧ AllSessions x g ∧
      ∃ d scores cs actual, newGame d scores = .ok (.waiting d scores) ∧
        replay (.waiting d scores) cs = .ok actual ∧
        RustLifecycle.executeAll (encode (.waiting d scores)) cs = .ok (encode actual) ∧
        Reproduces actual g := by
  rw [restore_eq] at ok
  cases e : loadGame s with
  | error => simp [e,Except.map] at ok
  | ok g =>
    simp [e,Except.map] at ok
    subst x
    obtain ⟨d,sc,cs,a,init,path,rel⟩ := accepted_snapshot_replay e
    have v : (Game.waiting d sc).valid := by
      cases d
      · exact initial_valid (d := 1) (s := sc) init
      · exact initial_valid (d := 0) (s := sc) init
    refine ⟨g,rfl,all_sessions g (load_valid e).1,d,sc,cs,a,init,path,?_,rel⟩
    rw [RustLifecycle.execute_all_eq _ _ v,path]
    rfl

/- Direct Engine methods have no waiting state. They select a player from
the hand cache and return that player even if the next turn changes. -/
namespace Direct
open RustTransitionModel RustTransitionEquivalence

def methods := r#"    pub fn current_player(&self) -> Option<Player> {
        self.state.next_player
    }

    pub fn hand_winner(&self) -> Option<Player> {
        self.hand_winner
    }

    pub fn match_winner(&self) -> Option<Player> {
        self.match_winner
    }

    pub fn is_hand_over(&self) -> bool {
        self.hand_winner.is_some()
    }

    pub fn is_match_over(&self) -> bool {
        self.match_winner.is_some()
    }

    pub fn legal_actions_for_current_player(&self) -> Result<Vec<Action>, EngineError> {
        let player = self
            .current_player()
            .ok_or(EngineError::HandAlreadyDecided)?;
        self.legal_actions(player)
    }

    pub fn strategic_legal_actions_for_current_player(&self) -> Result<Vec<Action>, EngineError> {
        Ok(filter_strategic_actions(
            self.legal_actions_for_current_player()?,
        ))
    }

    pub fn apply_action_for_current_player(
        &mut self,
        action: &Action,
    ) -> Result<Player, EngineError> {
        let player = self
            .current_player()
            .ok_or(EngineError::HandAlreadyDecided)?;
        self.apply_action(player, action)?;
        Ok(player)
    }"#

def matchesSource (src : String) (offset : Nat) : Bool :=
  (src.toList.drop offset).take methods.length == methods.toList

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem source :
    (matchesSource VerifiedDispatch.engineSource 5309 ||
      matchesSource VerifiedDispatch.engineSource 5291) = true := by decide

theorem getters (h : Hand) (v : Valid h) :
    let c := cached h
    (c.next,c.handWinner,c.matchWinner,c.handWinner.isSome,c.matchWinner.isSome) =
      (h.actor,h.winner,champion h.score,h.winner.isSome,(champion h.score).isSome) := by
  rw [cache_fields h v]

def menuFor (h : Hand) (c : Caches) (b : Bool) : Except Error (List Action) :=
  match c.next with
  | none => .error .handOver
  | some p => if b then strategic h p else legal h p

theorem menu_eq (h : Hand) (v : Valid h) (b : Bool) :
    menuFor h (cached h) b = (Game.seated h).queryCurrent b := by
  unfold menuFor
  rw [cache_fields h v]
  cases e : h.actor <;> cases b <;>
    simp [e,Game.queryCurrent,Game.current,Game.hand,Game.query,Bind.bind,Except.bind,
      legal_actions h _ v, strategic_actions h _ v]

def play (h : Hand) (c : Caches) (a : Action) : Except Error (Seat × Hand × Caches) :=
  match c.next with
  | none => .error .handOver
  | some p => (applyCached h c p a).map fun pair => (p,pair)

theorem play_eq (h : Hand) (v : Valid h) (a : Action) :
    play h (cached h) a = match h.actor with
      | none => .error .handOver
      | some p => (h.step p a).map fun g => (p,g,cached g) := by
  have turn : (cached h).next = h.actor := by rw [cache_fields h v]
  unfold play
  rw [turn]
  cases h.actor with
  | none => rfl
  | some p =>
    simp only [apply_cached h p a v]
    cases h.step p a <;> rfl

end Direct
end Truco.RustContract
