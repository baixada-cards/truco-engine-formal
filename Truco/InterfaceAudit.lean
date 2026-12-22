import Truco.RustContract
import Truco.RustApi
import Truco.RustHandImport

/-! Additional typed interface coverage. Borrowed values are represented by
immutable snapshots at the instant of the getter. Serialization and the
interpretation of the witnessed Rust bodies retain the existing trust boundary. -/
namespace Truco.InterfaceAudit
open Engine RustMatchModel RustTransitionModel RustViews

namespace Source

def matchBodies : List (Nat × String × String) := [
  (2420,r#"
    pub fn score(&self) -> &Score {
"#,"        &self.score"),
  (2483,r#"
    pub fn winner(&self) -> Option<Player> {
"#,"        self.winner"),
  (2555,r#"
    pub fn current_hand(&self) -> Option<&Engine> {
"#,"        self.current_hand.as_ref()"),
  (2649,r#"
    pub fn dealer_for_next_hand(&self) -> Player {
"#,"        self.next_dealer"),
  (4892,r#"
    pub fn legal_actions_for_current_player(&self) -> Result<Vec<Action>, EngineError> {
"#,"        self.active_hand()?.legal_actions_for_current_player()"),
  (5051,r#"
    pub fn strategic_legal_actions_for_current_player(&self) -> Result<Vec<Action>, EngineError> {
"#,"        self.active_hand()?\n            .strategic_legal_actions_for_current_player()"),
  (5545,r#"
    pub fn legal_actions(&self, player: Player) -> Result<Vec<Action>, EngineError> {
"#,"        self.active_hand()?.legal_actions(player)"),
  (5688,r#"
    pub fn strategic_legal_actions(&self, player: Player) -> Result<Vec<Action>, EngineError> {
"#,"        self.active_hand()?.strategic_legal_actions(player)")]

def engineBodies : List (Nat × String × String) := [
  (9901,r#"
    pub fn state(&self) -> &GameState {
"#,"        &self.state")]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem getters_and_queries :
    RustViews.Source.layouts RustLifecycle.matchSource 104 matchBodies = true ∧
    RustViews.Source.layouts RustLifecycle.engineSource 18 engineBodies = true := by decide

end Source

abbrev HandRef := Hand × Caches

/-- The public GameState getter borrows only state fields. It exposes neither
winner cache, but does expose private cards and the historical board. -/
structure RawHandFields where
  dealer : Seat
  next : Option Seat
  score : Scores
  stake : Stake
  turnup : Card
  hands : Hands
  rounds : List Round
  leader : Seat
  plays : List Play
  last : Option Seat
  pendingRaise : Option Offer
  pendingDecision : Option Seat

def rawHand (h : Hand) (c : Caches) : RawHandFields :=
  ⟨h.dealer,c.next,h.score,h.stake,h.turnup,h.hands,h.rounds,c.leader,h.lead.toList,h.last,
    (match h.phase with | .pending o => some o | _ => none),
    (match h.phase with | .decision p => some p | _ => none)⟩

def handState (h : Hand) : RawHandFields :=
  ⟨h.dealer,h.actor,h.score,h.stake,h.turnup,h.hands,h.rounds,h.leader,h.lead.toList,h.last,
    (match h.phase with | .pending o => some o | _ => none),
    (match h.phase with | .decision p => some p | _ => none)⟩

theorem hand_state (h : Hand) (v : Valid h) : rawHand h (cached h) = handState h := by
  rw [RustTransitionEquivalence.cache_fields h v]
  rfl

/-- Covers score(), winner(), dealer_for_next_hand(), current_hand() and
current_player() together, before or after any successful command. -/
def getters (x : State) : Scores × Option Seat × Seat × Option HandRef × Option Seat :=
  (x.score,x.winner,x.nextDealer,x.current,x.current.bind (fun (_,c) => c.next))

def specGetters (g : Game) : Scores × Option Seat × Seat × Option HandRef × Option Seat :=
  (g.score,champion g.score,g.dealer,
    g.hand.map (fun h => (h,cached h)),g.actor)

theorem getters_eq (g : Game) (v : g.valid) : getters (encode g) = specGetters g := by
  simp only [getters,specGetters,encode,RustEquivalence.score_winner]
  cases g with
  | waiting => rfl
  | seated h => simp [Game.hand,Game.actor,RustTransitionEquivalence.cache_fields h v]

/-- Following the borrowed hand through the raw GameState getter gives exactly
its corresponding specification fields after every reachable match prefix. -/
theorem match_hand_state (g : Game) (v : g.valid) :
    ((encode g).current.map fun (h,c) => rawHand h c) = g.hand.map handState := by
  cases g with
  | waiting => rfl
  | seated h => simp [encode,Game.hand,hand_state h v]

/-- Native Match::start_hand returns a reference to the new Engine on success.
We read the referenced hand's state at that point, in addition to the updated
Match. -/
noncomputable def startNative (x : State) (t : Card) (cs : Hands) :
    Except Error (Option HandRef × State) :=
  (RustLifecycle.start x t cs).map fun y => (y.current,y)

def specStartNative (g : Game) (t : Card) (cs : Hands) :
    Except Error (Option HandRef × Game) :=
  (g.start t cs).map fun y => (y.hand.map (fun h => (h,cached h)),y)

theorem start_native_eq (g : Game) (t : Card) (cs : Hands) :
    startNative (encode g) t cs = (specStartNative g t cs).map RustSession.liftPair := by
  unfold startNative specStartNative
  rw [RustLifecycle.start_eq]
  cases g.start t cs <;> rfl

theorem start_returns_hand (g : Game) (t : Card) (cs : Hands) {ref : Option HandRef} {y : State}
    (ok : startNative (encode g) t cs = .ok (ref,y)) :
    ∃ h, ref = some (h,cached h) ∧ y = encode (.seated h) ∧ Valid h := by
  rw [start_native_eq] at ok
  cases e : g.start t cs with
  | error => simp [specStartNative,Except.map,e] at ok
  | ok z =>
    obtain ⟨_,_,rfl,v⟩ := start_iff.mp e
    simp [specStartNative,Except.map,e,RustSession.liftPair,Game.hand] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨_,rfl,rfl,v⟩

noncomputable def checkedGetters (engine matchText : String) (x : State) :=
  if RustViews.Source.layouts matchText 104 Source.matchBodies &&
      RustViews.Source.layouts engine 18 Source.engineBodies then
    some (getters x,x.current.map fun (h,c) => rawHand h c)
  else none

theorem source_getters (g : Game) (v : g.valid) :
    checkedGetters RustLifecycle.engineSource RustLifecycle.matchSource (encode g) =
      some (specGetters g,g.hand.map handState) := by
  simp [checkedGetters,Source.getters_and_queries.1,Source.getters_and_queries.2,
    getters_eq g v,match_hand_state g v]

/-- Explicit-player and current-player menus through the witnessed Match
methods, including the absence of an active hand and invalid numeric seats. -/
def checkedMenus (source : String) (x : State) (id : Nat) (strategic : Bool) :=
  if RustViews.Source.layouts source 104 Source.matchBodies then
    some (RustSession.rustQuery x id strategic,queryCurrent x strategic)
  else none

theorem source_match_menus (g : Game) (v : g.valid) (id : Nat) (strategic : Bool) :
    checkedMenus RustLifecycle.matchSource (encode g) id strategic =
      some (RustSession.queryFor g id strategic,g.queryCurrent strategic) := by
  simp [checkedMenus,Source.getters_and_queries.1,
    RustSession.query_eq g v,RustMatchEquivalence.match_query_current g strategic v]

/- The typed API trace uses ApiMatch's actual return types. In particular,
start returns the new public snapshot, and an action returns the prior actor
and the updated public snapshot. -/
namespace Api

inductive Request where
  | newMatch (dealer : Nat) (s : Scores)
  | fromState (s : SavedGame)
  | start (t : Card) (cs : Hands)
  | apply (a : Action)
  | publicView
  | privateView (id : Nat)
  | legalActions
  | exportState

inductive Reply where
  | done
  | publicView (s : PublicMatch)
  | privateView (p : PrivateMatch)
  | acted (p : RustApi.ActionResult)
  | menu (as : List Action)
  | saved (s : SavedGame)

abbrev Result (α : Type) := Except Error (Reply × α)

def castPair {α β : Type} (f : α → Reply) (r : Except Error (α × β)) : Result β :=
  r.map fun (a,x) => (f a,x)

def created {α : Type} (r : Except Error α) : Result α :=
  r.map fun x => (.done,x)

def read {α β : Type} (x : β) (f : α → Reply) (r : Except Error α) : Result β :=
  r.map fun a => (f a,x)

noncomputable def run (x : State) : Request → Result State
  | .newMatch id s => created (RustApi.new id s)
  | .fromState s => created (RustApi.fromState s)
  | .start t cs => castPair .publicView (RustApi.startHand x t cs)
  | .apply a => castPair .acted (RustApi.applyCurrent x a)
  | .publicView => .ok (.publicView (RustApi.publicView x),x)
  | .privateView id => read x .privateView (RustApi.playerView x id)
  | .legalActions => read x .menu (RustApi.legalCurrent x)
  | .exportState => .ok (.saved (RustApi.exportState x),x)

def spec (g : Game) : Request → Result Game
  | .newMatch id s => created (RustSession.newFor id s)
  | .fromState s => created (loadGame s)
  | .start t cs => castPair .publicView (RustApi.startSpec g t cs)
  | .apply a => castPair .acted (RustApi.currentSpec g a)
  | .publicView => .ok (.publicView (matchRecord g),g)
  | .privateView id => read g .privateView ((g.playerViewFor id).map repackagePrivate)
  | .legalActions => read g .menu (g.queryCurrent false)
  | .exportState => .ok (.saved g.save,g)

theorem run_eq (g : Game) (v : g.valid) (req : Request) :
    run (encode g) req = (spec g req).map RustSession.liftPair := by
  cases req <;> simp only [run,spec,RustApi.new_eq,RustApi.from_state_eq,RustApi.start_eq g v,
    RustApi.current_eq g v,RustApi.public_eq g v,RustApi.player_eq g v,
    RustApi.legal_current_eq g v,RustApi.export_eq g v,created,read,castPair,RustSession.mapped,RustSession.liftPair] <;> rfl

theorem preserve (g : Game) (v : g.valid) (req : Request) {r : Reply} {y : Game}
    (h : spec g req = .ok (r,y)) : y.valid := by
  cases req with
  | newMatch d s =>
    cases e : RustSession.newFor d s <;> simp [spec,created,e,Except.map] at h
    exact h.2 ▸ RustSession.initial_valid e
  | fromState s =>
    cases e : loadGame s <;> simp [spec,created,e,Except.map] at h
    exact h.2 ▸ (load_valid e).1
  | start t cs =>
    cases e : g.start t cs <;> simp [spec,castPair,RustApi.startSpec,e,Except.map] at h
    exact h.2 ▸ (match_progress v (.start e)).1
  | apply a =>
    cases e : g.stepCurrent a with
    | error => simp [spec,castPair,RustApi.currentSpec,e,Except.map] at h
    | ok py =>
      obtain ⟨p,z⟩ := py
      simp [spec,castPair,RustApi.currentSpec,e,Except.map] at h
      exact h.2 ▸ (match_progress v (.act (current_action.mp e).2)).1
  | publicView | exportState =>
    simp [spec] at h
    exact h.2 ▸ v
  | privateView id =>
    cases e : g.playerViewFor id <;> simp [spec,read,Except.map,e] at h
    exact h.2 ▸ v
  | legalActions =>
    cases e : g.queryCurrent false <;> simp [spec,read,Except.map,e] at h
    exact h.2 ▸ v

def commit {α : Type} (x : α) (r : Result α) := RustApi.commit x r

def trace {α : Type} (apply : α → Request → Result α) (x : α) :
    List Request → List (Except Error Reply × α)
  | [] => []
  | r :: rs =>
    let f := commit x (apply x r)
    f :: trace apply f.2 rs

theorem call (g : Game) (v : g.valid) (r : Request) :
    commit (encode g) (run (encode g) r) = RustSession.liftPair (commit g (spec g r)) ∧
      (commit g (spec g r)).2.valid := by
  unfold commit
  rw [run_eq g v,RustApi.commit_eq]
  cases e : spec g r with
  | error => exact ⟨rfl,v⟩
  | ok py =>
    obtain ⟨p,y⟩ := py
    exact ⟨rfl,preserve g v r e⟩

theorem session (g : Game) (v : g.valid) (commands : List Request) :
    trace run (encode g) commands = (trace spec g commands).map RustSession.liftPair ∧
      ∀ f ∈ trace spec g commands, f.2.valid := by
  induction commands generalizing g with
  | nil => simp [trace]
  | cons r rs ih =>
    obtain ⟨eq,good⟩ := call g v r
    obtain ⟨tail,all⟩ := ih _ good
    simp only [trace,eq,List.map_cons,List.mem_cons]
    exact ⟨congrArg (List.cons _) tail,fun f mem => by
      rcases mem with rfl | mem
      · exact good
      · exact all f mem⟩

theorem new_session (id : Nat) (s : Scores) (rs : List Request) :
    (RustApi.new id s).map (fun x => trace run x rs) =
      (RustSession.newFor id s).map (fun g => (trace spec g rs).map RustSession.liftPair) := by
  rw [RustApi.new_eq]
  cases e : RustSession.newFor id s with
  | error => rfl
  | ok g => exact congrArg Except.ok (session g (RustSession.initial_valid e) rs).1

theorem restored_session (s : SavedGame) (rs : List Request) :
    (RustApi.fromState s).map (fun x => trace run x rs) =
      (loadGame s).map (fun g => (trace spec g rs).map RustSession.liftPair) := by
  rw [RustApi.from_state_eq]
  cases e : loadGame s with
  | error => rfl
  | ok g => exact congrArg Except.ok (session g (load_valid e).1 rs).1

/-- The composed source-linked loader in RustContract and the ApiMatch
constructor agree, including failed validation and normalization. -/
theorem from_state_contract (s : SavedGame) : RustApi.fromState s = RustContract.restoreMatch s := by
  rw [RustApi.from_state_eq,RustContract.restore_eq]

theorem restored_contract_session (s : SavedGame) (rs : List Request) :
    (RustContract.restoreMatch s).map (fun x => trace run x rs) =
      (loadGame s).map (fun g => (trace spec g rs).map RustSession.liftPair) := by
  rw [← from_state_contract]
  exact restored_session s rs

noncomputable def checkedTrace (source : String) (x : State) (rs : List Request) :=
  if source = RustApi.apiWitness then some (trace run x rs) else none

theorem source_session (g : Game) (v : g.valid) (rs : List Request) :
    checkedTrace RustApi.apiSource (encode g) rs =
      some ((trace spec g rs).map RustSession.liftPair) := by
  simp [checkedTrace,RustApi.api_source,(session g v rs).1]

end Api

namespace History

/-- The Rust observation is computed from the state's stored caches, rather
than by first reconstructing a Lean hand. -/
def observed (x : State) (q : Seat) :=
  x.current.map fun (h,c) => (rustPublic h c,h.hands q,
    match query x q false with | .ok as => as | .error _ => [])

def frame (q : Seat) (c : Command) (x : State) :=
  let own := match c with
    | .act p a => if p = q then some a else none
    | .start .. => none
  (own,observed x q)

theorem frame_eq (q : Seat) (c : Command) (g : Game) (v : g.valid) :
    frame q c (encode g) = projectFrame (Engine.frame q c g) := by
  have prior := frame_projection q (c,g) v
  rw [← prior]
  cases g <;> rfl

/-- A realized log with Rust states at each prefix, independent of a supplied
Lean execution log. Errors abort, like Engine.record. -/
noncomputable def record (x : State) : List Command → Except Error (List (Command × State) × State)
  | [] => .ok ([],x)
  | c :: cs => (match c with
      | .start t cards => RustLifecycle.start x t cards
      | .act p a => step x p a).bind fun y =>
      (record y cs).map fun (log,z) => ((c,y) :: log,z)

def liftLog (r : List (Command × Game) × Game) : List (Command × State) × State :=
  (r.1.map fun (c,g) => (c,encode g),encode r.2)

theorem record_eq (g : Game) (v : g.valid) (cs : List Command) :
    record (encode g) cs = (Engine.record g cs).map liftLog := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih =>
    have eq : (match c with
      | .start t cards => RustLifecycle.start (encode g) t cards
      | .act p a => step (encode g) p a) = ((Command.run g c).map encode) := by
      cases c with
      | start => exact RustLifecycle.start_eq g _ _
      | act => exact RustMatchEquivalence.match_step g _ _ v
    rw [record.eq_def,Engine.record]
    dsimp only
    rw [eq]
    cases e : Command.run g c with
    | error => rfl
    | ok y =>
      have event : Event g y := by cases c with | start => exact .start e | act => exact .act e
      simp only [Except.map,Except.bind]
      rw [ih y (match_progress v event).1]
      cases Engine.record y cs with
      | error => rfl
      | ok pair => cases pair; rfl

/-- Running the actual lifecycle model and recording the observable frame at
each prefix agrees with the projected Lean transcript, including the first
failure if an attempted history is illegal. -/
noncomputable def transcript (q : Seat) (x : State) (cs : List Command) :=
  (record x cs).map fun (log,z) => (log.map fun (c,y) => frame q c y,z)

def specTranscript (q : Seat) (g : Game) (cs : List Command) :=
  (Engine.record g cs).map fun (log,z) =>
    ((Engine.transcript q log).map projectFrame,encode z)

theorem record_valid {g : Game} (v : g.valid) {cs : List Command} {log : List (Command × Game)}
    {z : Game} (e : Engine.record g cs = .ok (log,z)) :
    (∀ x ∈ log, x.2.valid) ∧ z.valid := by
  induction cs generalizing g log z with
  | nil =>
    simp [Engine.record] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨by simp,v⟩
  | cons c cs ih =>
    cases first : Command.run g c with
    | error => simp [Engine.record,first,Except.bind] at e
    | ok y =>
      have event : Event g y := by cases c with | start => exact .start first | act => exact .act first
      have vy := (match_progress v event).1
      cases tail : Engine.record y cs with
      | error => simp [Engine.record,first,tail,Except.bind,Except.map] at e
      | ok p =>
        obtain ⟨entries,last⟩ := p
        simp [Engine.record,first,tail,Except.bind,Except.map] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨all,final⟩ := ih vy tail
        refine ⟨?_,final⟩
        intro x mem
        simp only [List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact vy
        · exact all x mem

theorem log_frames (q : Seat) (log : List (Command × Game))
    (good : ∀ x ∈ log, x.2.valid) :
    (log.map (fun (c,y) => frame q c (encode y))) =
      (Engine.transcript q log).map projectFrame := by
  induction log with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨c,y⟩ := f
    simp only [List.map_cons,Engine.transcript]
    rw [frame_eq q c y (good (c,y) (by simp))]
    congr 1
    exact ih (fun x mem => good x (by simp [mem]))

theorem trace_eq (q : Seat) (g : Game) (v : g.valid) (cs : List Command) :
    transcript q (encode g) cs = specTranscript q g cs := by
  unfold transcript specTranscript
  rw [record_eq g v]
  cases e : Engine.record g cs with
  | error => rfl
  | ok pair =>
    obtain ⟨log,z⟩ := pair
    have good := (record_valid v e).1
    simp only [Except.map,liftLog,List.map_map,Function.comp_def]
    rw [← log_frames q log good]

/-- A hidden play by either seat, including a scoring final reply, leaves
exactly the same realized Rust observation for the other seat regardless of
which of two legal hidden plays was selected. The actual private poststates
remain available to the engine and are not included in this equality. -/
theorem hidden_move {h g k : Hand} (v : Valid h) (p : Seat) (i j : String)
    (left : h.step p (.card i true) = .ok g)
    (right : h.step p (.card j true) = .ok k) :
    (transcript (!p) (encode (.seated h)) [.act p (.card i true)]).map Prod.fst =
      (transcript (!p) (encode (.seated h)) [.act p (.card j true)]).map Prod.fst := by
  rw [trace_eq (!p) (.seated h) v,trace_eq (!p) (.seated h) v]
  have eL : (Game.seated h).step p (.card i true) = .ok (.seated g) := by
    simp [Game.step,Game.hand,left,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have eR : (Game.seated h).step p (.card j true) = .ok (.seated k) := by
    simp [Game.step,Game.hand,right,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have hidden := Engine.hidden_step (xs := []) (ys := []) rfl left right
  simpa [specTranscript,Engine.record,Command.run,eL,eR,Except.bind,Except.map] using
    congrArg (fun log => Except.ok (ε := Error) (log.map projectFrame)) hidden

end History
end Truco.InterfaceAudit
