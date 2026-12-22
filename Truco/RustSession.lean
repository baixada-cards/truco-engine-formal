import Truco.RustLifecycle
import Truco.RustViews

/-! The typed Match interface as a request/response system. Every prefix
has an observable result, including a failed request followed by a retry.
A new or restored instance replaces the old one only on success. -/
namespace Truco.RustSession
open Engine RustMatchModel RustMatchEquivalence

inductive Request where
  | init (dealer : Nat) (score : Scores)
  | restore (saved : SavedGame)
  | roundtrip
  | start (turn : Card) (cards : Hands)
  | act (player : Nat) (action : Action)
  | current (action : Action)
  | query (player : Nat) (strategic : Bool)
  | queryCurrent (strategic : Bool)
  | publicView
  | playerView (player : Nat)
  | exportState

inductive Reply where
  | done
  | acted (p : Seat)
  | menu (actions : List Action)
  | saved (snapshot : SavedGame)
  | snapshot (value : RustViews.PublicMatch)
  | privateView (value : RustViews.PrivateMatch)

def newFor (d : Nat) (s : Scores) : Except Error Game :=
  match d with
  | 0 => newGame true s
  | 1 => newGame false s
  | _ => .error .invalidState

theorem initial_eq (d : Nat) (s : Scores) :
    RustLifecycle.initial d s = (newFor d s).map encode := by
  rw [RustLifecycle.initial_eq]
  match d with
  | 0 | 1 | _+2 => rfl

theorem initial_valid {d : Nat} {s : Scores} {x : Game} (ok : newFor d s = .ok x) : x.valid := by
  unfold newFor at ok
  split at ok
  all_goals
    simp [newGame, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at ok
  all_goals split at ok <;> simp_all [Game.valid]
  all_goals subst x; assumption

noncomputable def load (s : SavedGame) := (RustMatch.load s).map withCaches

theorem load_eq (s : SavedGame) : load s = (loadGame s).map encode := by
  rw [load, RustMatch.load_eq]
  cases loadGame s <;> simp [Except.map,encode_caches]

def queryFor (x : Game) (id : Nat) (b : Bool) : Except Error (List Action) :=
  match id with
  | 0 => x.query true b
  | 1 => x.query false b
  | _ => match x.hand with
    | none => .error .noHand
    | some h => .error h.turnError

def rustQuery (x : State) (id : Nat) (b : Bool) : Except Error (List Action) :=
  match id with
  | 0 => query x true b
  | 1 => query x false b
  | _ => match x.current with
    | none => .error .noHand
    | some (_,c) => if c.handWinner.isSome then .error .handOver else .error .outOfTurn

theorem query_eq (x : Game) (v : x.valid) (id : Nat) (b : Bool) :
    rustQuery (encode x) id b = queryFor x id b := by
  match id with
  | 0 => exact match_query _ true _ v
  | 1 => exact match_query _ false _ v
  | _+2 =>
    cases x with
    | waiting => rfl
    | seated h =>
      cases ph : h.phase <;>
        simp [rustQuery,queryFor,encode,Game.hand,RustTransitionModel.cached,
          ph,Hand.turnError,Hand.actor]

abbrev Result (α : Type) := Except Error (Reply × α)
def update {α : Type} (r : Except Error α) : Result α :=
  r.map fun y => (.done,y)
def acted {α : Type} (r : Except Error (Seat × α)) : Result α :=
  r.map fun (p,y) => (.acted p,y)
def menu {α : Type} (x : α) (r : Except Error (List Action)) : Result α :=
  r.map fun actions => (.menu actions,x)

def spec (x : Game) : Request → Result Game
  | .init d s => update (newFor d s)
  | .restore s => update (loadGame s)
  | .roundtrip => update (loadGame x.save)
  | .start t cs => update (x.start t cs)
  | .act p a => update (x.stepFor p a)
  | .current a => acted (x.stepCurrent a)
  | .query p b => menu x (queryFor x p b)
  | .queryCurrent b => menu x (x.queryCurrent b)
  | .publicView => .ok (.snapshot (RustViews.matchRecord x),x)
  | .playerView id => ((x.playerViewFor id).map RustViews.repackagePrivate).map (fun z => (.privateView z,x))
  | .exportState => .ok (.saved x.save,x)

noncomputable def rust (x : State) : Request → Result State
  | .init d s => update (RustLifecycle.initial d s)
  | .restore s => update (load s)
  | .roundtrip => update (load (RustViews.rustMatchExport x))
  | .start t cs => update (RustLifecycle.start x t cs)
  | .act p a => update (stepFor x p a)
  | .current a => acted (stepCurrent x a)
  | .query p b => menu x (rustQuery x p b)
  | .queryCurrent b => menu x (queryCurrent x b)
  | .publicView => .ok (.snapshot (RustViews.rustMatchPublic x),x)
  | .playerView id => (RustViews.rustMatchPrivate x id).map (fun z => (.privateView z,x))
  | .exportState => .ok (.saved (RustViews.rustMatchExport x),x)

def liftPair {α : Type} (r : α × Game) := (r.1,encode r.2)

theorem mapped {α β γ : Type} (f : α → β) (g : β → γ) (r : Except Error α) :
    (r.map f).map g = r.map (fun a => g (f a)) := by cases r <;> rfl

theorem request_eq (x : Game) (v : x.valid) (req : Request) :
    rust (encode x) req = (spec x req).map liftPair := by
  cases req <;> simp only [rust,spec,initial_eq,load_eq,RustViews.match_export x v,
    RustLifecycle.start_eq,numeric_action _ _ _ v,match_step_current _ _ v,
    RustViews.match_public x v,RustViews.match_private x v,query_eq _ v,match_query_current _ _ v,update,menu,acted]
  all_goals first | rfl | simp only [mapped, liftPair, encode_caches] <;> rfl

theorem act_event {x y : Game} {id : Nat} {a : Action} (ok : x.stepFor id a = .ok y) :
    Event x y := by
  match id with
  | 0 => exact .act (p := true) ok
  | 1 => exact .act (p := false) ok
  | _+2 => cases x <;> simp [Game.stepFor,Game.hand] at ok

theorem preserve {x y : Game} (v : x.valid) {req : Request} {reply : Reply}
    (ok : spec x req = .ok (reply,y)) : y.valid := by
  cases req with
  | init d s =>
    cases e : newFor d s <;> simp [spec,update,e,Except.map] at ok
    exact ok.2 ▸ initial_valid e
  | restore s =>
    cases e : loadGame s <;> simp [spec,update,e,Except.map] at ok
    exact ok.2 ▸ (load_valid e).1
  | roundtrip =>
    cases e : loadGame x.save <;> simp [spec,update,e,Except.map] at ok
    exact ok.2 ▸ (load_valid e).1
  | start t cs =>
    cases e : x.start t cs <;> simp [spec,update,e,Except.map] at ok
    exact ok.2 ▸ (match_progress v (.start e)).1
  | act p a =>
    cases e : x.stepFor p a <;> simp [spec,update,e,Except.map] at ok
    exact ok.2 ▸ (match_progress v (act_event e)).1
  | current a =>
    cases e : x.stepCurrent a with
    | error => simp [spec,acted,e,Except.map] at ok
    | ok pair =>
      rcases pair with ⟨p,g⟩
      simp [spec,acted,e,Except.map] at ok
      exact ok.2 ▸ (match_progress v (.act (current_action.mp e).2)).1
  | query p b =>
    cases e : queryFor x p b <;> simp [spec,menu,e,Except.map] at ok
    exact ok.2 ▸ v
  | queryCurrent b =>
    cases e : x.queryCurrent b <;> simp [spec,menu,e,Except.map] at ok
    exact ok.2 ▸ v
  | playerView id =>
    cases e : x.playerViewFor id <;> simp [spec,e,Except.map] at ok
    exact ok.2 ▸ v
  | publicView | exportState =>
    simp [spec] at ok
    exact ok.2 ▸ v

/-- A failed call reports the error, retaining the state for later requests.
This is the API's commit policy, independent of serialization. -/
def commit {α : Type} (x : α) : Result α → Except Error Reply × α
  | .error e => (.error e,x)
  | .ok (reply,y) => (.ok reply,y)

theorem call_eq (x : Game) (v : x.valid) (req : Request) :
    commit (encode x) (rust (encode x) req) = liftPair (commit x (spec x req)) ∧
    (commit x (spec x req)).2.valid := by
  rw [request_eq x v]
  cases e : spec x req with
  | error => exact ⟨rfl,v⟩
  | ok pair =>
    obtain ⟨r,y⟩ := pair
    exact ⟨rfl,preserve v e⟩

/-- A log includes the response and every resulting state. It is an internal
verification trace. A caller receives only the selected reply. -/
def trace {α : Type} (run : α → Request → Result α) (x : α) :
    List Request → List (Except Error Reply × α)
  | [] => []
  | c :: cs =>
    let frame := commit x (run x c)
    frame :: trace run frame.2 cs

theorem session (x : Game) (v : x.valid) (cs : List Request) :
    trace rust (encode x) cs = (trace spec x cs).map liftPair ∧
    ∀ frame ∈ trace spec x cs, frame.2.valid := by
  induction cs generalizing x with
  | nil => simp [trace]
  | cons c cs ih =>
    obtain ⟨eq,good⟩ := call_eq x v c
    obtain ⟨tail,all⟩ := ih _ good
    simp only [trace,eq,List.map_cons,List.mem_cons]
    exact ⟨congrArg (List.cons _) tail,fun f mem => by
      rcases mem with rfl | mem
      · exact good
      · exact all f mem⟩

/-- Any prefix can be followed by an arbitrarily chosen request. The
Rust-model poststate is still in the image of a valid Lean game. -/
theorem prefix_closed (x : Game) (v : x.valid) (cs : List Request)
    (f : Except Error Reply × State) (mem : f ∈ trace rust (encode x) cs) :
    ∃ y : Game, y.valid ∧ f.2 = encode y ∧
      (∀ req, rust f.2 req = (spec y req).map liftPair) ∧
      RustViews.rustMatchPublic f.2 = RustViews.matchRecord y ∧
      (∀ id, RustViews.rustMatchPrivate f.2 id =
        (y.playerViewFor id).map RustViews.repackagePrivate) ∧
      RustViews.rustMatchExport f.2 = y.save := by
  obtain ⟨eq,all⟩ := session x v cs
  rw [eq,List.mem_map] at mem
  obtain ⟨⟨r,y⟩,member,rfl⟩ := mem
  have good : y.valid := all _ member
  exact ⟨y,good,rfl,request_eq y good,RustViews.match_public y good,
    RustViews.match_private y good,RustViews.match_export y good⟩

/-- No validity precondition on the incoming save. -/
theorem restored_session (saved : SavedGame) (cs : List Request) :
    (load saved).map (fun x => trace rust x cs) =
      (loadGame saved).map (fun g => (trace spec g cs).map liftPair) := by
  rw [load_eq]
  cases ok : loadGame saved with
  | error => rfl
  | ok g => exact congrArg Except.ok (session g (load_valid ok).1 cs).1

theorem new_session (id : Nat) (s : Scores) (cs : List Request) :
    (RustLifecycle.initial id s).map (fun x => trace rust x cs) =
      (newFor id s).map (fun g => (trace spec g cs).map liftPair) := by
  rw [initial_eq]
  cases ok : newFor id s with
  | error => rfl
  | ok g => exact congrArg Except.ok (session g (initial_valid ok) cs).1

end Truco.RustSession
