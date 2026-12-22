import Truco.EngineCorrespondence
import Truco.AuditContract

/-! The earlier session theorem uses the cached transition model. Here each
hand step consumes the literal stores from the source-checked dispatcher,
including the winner caches fed back to Match. Source check failure is an
outer none and cannot masquerade as a rejected request. -/
namespace Truco.ReviewedSession
open Engine RustMatchModel RustSession MoveAudit.HandStores
open RustTransitionModel RustTransitionEquivalence

def stores (s : Static × VerifiedResponse.State) : Caches :=
  ⟨s.2.next,s.2.leader,s.1.first,s.2.winner,s.2.matchWinner⟩

theorem stores_eq (h : Hand) (v : Valid h) : stores (expected h) = cached h := by
  rw [← packed_eq h v]
  rfl

noncomputable def applyHand (h : Hand) (p : Seat) (a : Action) :=
  (checkedDispatch h p a).map (Except.map (fun s => (AuditContract.unpack s,stores s)))

theorem hand_eq (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    applyHand h p a = some (applyCached h (cached h) p a) := by
  rw [applyHand,checked_full_step h p a v,apply_cached h p a v]
  cases e : h.step p a with
  | error => rfl
  | ok y => simp [Except.map,AuditContract.lossless,stores_eq y (valid_step v e)]

noncomputable def applySeat (x : State) (p : Seat) (a : Action) : Option (Except Error State) :=
  match x.current with
  | none => some (.error .noHand)
  | some (h,_) => (applyHand h p a).map (Except.map fun hc =>
      RustLifecycle.synchronize { x with current := some hc })

theorem seat_eq (g : Game) (v : g.valid) (p : Seat) (a : Action) :
    applySeat (encode g) p a = some (step (encode g) p a) := by
  cases g with
  | waiting => rfl
  | seated h =>
    simp only [applySeat,step,encode,Game.hand,Option.map,hand_eq h p a v]
    cases applyCached h (cached h) p a with
    | error => rfl
    | ok pair => cases pair; rfl

noncomputable def actions (x : State) (p : Seat) (b : Bool) :
    Option (Except Error (List Action)) :=
  match x.current with
  | none => some (.error .noHand)
  | some (h,_) =>
    if b then RustAtomic.sourceStrategic h p
    else VerifiedMenu.checkedQuery VerifiedDispatch.engineSource VerifiedMenu.stateSource
      VerifiedMenu.rulesSource VerifiedOffer.librarySource h p

theorem actions_eq (g : Game) (v : g.valid) (p : Seat) (b : Bool) :
    actions (encode g) p b = some (query (encode g) p b) := by
  cases g with
  | waiting => rfl
  | seated h =>
    cases b <;> simp [actions,query,encode,Game.hand,RustAtomic.strategic_query h p v,
      VerifiedMenu.source_query_full h p v,legal_actions h p v,strategic_actions h p v]

/-- Call the standalone live constructor with the fields assembled by new_hand. -/
noncomputable def construct (d : Seat) (s : Scores) (t : Card) (cs : Hands) :=
  let f := RustLifecycle.freshFields d s t cs
  ImportAudit.fromDirect f.hand f.leader f.next

theorem construct_eq (d : Seat) (s : Scores) (t : Card) (cs : Hands) :
    construct d s t cs = RustLifecycle.newHand (if d then 0 else 1) s t cs := by
  unfold construct
  have live : (RustLifecycle.freshFields d s t cs).hand.winner = none := by
    rw [RustLifecycle.fresh_fields]
    simp only [deal,Hand.winner]
    cases chooser s <;> rfl
  rw [ImportAudit.from_direct_model _ _ _ live]
  cases d <;> simp only [RustLifecycle.newHand,RustLifecycle.inputSeat,↓reduceIte,
    Bool.false_eq_true,Bind.bind,Except.bind,RustHandImport.fromState]
  all_goals cases RustExtracted.normalizeTyped _ <;> simp only [Except.bind]
  all_goals cases RustValidator.validateNormalized _ _ _ _ <;> rfl

noncomputable def start (x : State) (t : Card) (cs : Hands) : Except Error State :=
  if x.winner.isSome then .error .matchOver
  else if x.current.any (fun c => !c.2.handWinner.isSome) then .error .inProgress
  else (construct x.nextDealer x.score t cs).map fun h => { x with current := some h }

theorem start_eq (x : State) (t : Card) (cs : Hands) :
    start x t cs = RustLifecycle.start x t cs := by
  simp only [start,construct_eq,RustLifecycle.start]

/-- The raw numeric seat is tested against the cached actor before either
a lookup or a mutation. No invalid id is translated into a Seat. -/
noncomputable def applyId (x : State) (id : Nat) (a : Action) : Option (Except Error State) :=
  match x.current with
  | none => some (.error .noHand)
  | some (h,_) => (EngineCorrespondence.numericDispatch h id a).map (Except.map fun s =>
      RustLifecycle.synchronize { x with current := some (AuditContract.unpack s,stores s) })

theorem apply_id_eq (g : Game) (v : g.valid) (id : Nat) (a : Action) :
    applyId (encode g) id a = some (stepFor (encode g) id a) := by
  cases g with
  | waiting => cases id with
    | zero => rfl
    | succ n => cases n <;> rfl
  | seated h =>
    rw [numeric_action _ _ _ v]
    simp only [applyId,encode,Game.hand,Option.map,EngineCorrespondence.numeric_apply_action h v]
    have typed (p : Seat) :
        ((h.step p a).map expected).map (fun s =>
          RustLifecycle.synchronize { encode (.seated h) with
            current := some (AuditContract.unpack s,stores s) }) =
        ((Game.seated h).step p a).map encode := by
      rw [← RustMatchEquivalence.match_step _ _ _ v]
      apply Option.some.inj
      rw [← seat_eq _ v]
      simp only [applySeat,encode,Game.hand,Option.map,applyHand,checked_full_step h p a v]
      cases h.step p a <;> rfl
    match id with
    | 0 => exact congrArg some (typed true)
    | 1 => exact congrArg some (typed false)
    | _+2 => rfl

def queryId (x : State) (id : Nat) (b : Bool) : Option (Except Error (List Action)) :=
  match x.current with
  | none => some (.error .noHand)
  | some (h,_) => if b then EngineCorrespondence.numericStrategic h id
      else EngineCorrespondence.numericMenu h id

theorem query_id_eq (g : Game) (v : g.valid) (id : Nat) (b : Bool) :
    queryId (encode g) id b = some (rustQuery (encode g) id b) := by
  rw [query_eq g v]
  cases g with
  | waiting =>
    match id with
    | 0 | 1 | _+2 => rfl
  | seated h =>
    cases b <;> simp only [queryId,encode,Game.hand,Option.map,Bool.false_eq_true,↓reduceIte,
      EngineCorrespondence.numeric_strategic_actions h v,
      EngineCorrespondence.numeric_legal_actions h v]
    all_goals
      match id with
      | 0 | 1 | _+2 => rfl

def withActor {α : Type} (x : State) (f : Seat → Option (Except Error α)) :
    Option (Except Error α) :=
  match currentPlayer x with
  | .error e => some (.error e)
  | .ok p => f p

noncomputable def run (x : State) : Request → Option (RustSession.Result State)
  | .restore s => some (update (ImportAudit.fromMatchDirect s))
  | .roundtrip => some (update (ImportAudit.fromMatchDirect (RustViews.rustMatchExport x)))
  | .start t cs => some (update (start x t cs))
  | .act id a => (applyId x id a).map update
  | .current a => withActor x fun p =>
      (applySeat x p a).map (Except.map fun y => (.acted p,y))
  | .query id b => (queryId x id b).map (menu x)
  | .queryCurrent b => (withActor x fun p => actions x p b).map (menu x)
  | req => some (rust x req)

theorem run_eq (g : Game) (v : g.valid) (req : Request) :
    run (encode g) req = some (rust (encode g) req) := by
  have restore (s : SavedGame) : ImportAudit.fromMatchDirect s = RustSession.load s := by
    rw [ImportAudit.from_match_spec,RustSession.load_eq]
  cases req with
  | act id a => simp only [run,apply_id_eq g v,rust,Option.map]
  | query id b => simp only [run,query_id_eq g v,rust,Option.map]
  | current a =>
    simp only [run,withActor,rust,stepCurrent,acted,Bind.bind,seat_eq g v]
    cases currentPlayer (encode g) with
    | error => rfl
    | ok p =>
      simp only [Except.bind,Option.map]
      cases step (encode g) p a <;> rfl
  | queryCurrent b =>
    simp only [run,withActor,rust,queryCurrent,Bind.bind,actions_eq g v]
    cases currentPlayer (encode g) <;> rfl
  | restore s => simp only [run,rust,restore]
  | roundtrip => simp only [run,rust,restore]
  | start t cs => simp only [run,rust,start_eq]
  | init | publicView | playerView | exportState => rfl

noncomputable def execute (x : State) : List Request → Option (List (Except Error Reply × State))
  | [] => some []
  | c :: cs => do
    let result ← run x c
    let frame := commit x result
    return frame :: (← execute frame.2 cs)

theorem session_eq (g : Game) (v : g.valid) (cs : List Request) :
    execute (encode g) cs = some ((trace spec g cs).map liftPair) := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨eq,good⟩ := call_eq g v c
    simp only [execute,run_eq g v,Bind.bind,Option.bind,eq,trace,List.map_cons]
    rw [show (liftPair (commit g (spec g c))).2 =
      encode (commit g (spec g c)).2 from rfl, ih _ good]
    rfl

theorem restored (s : SavedGame) (cs : List Request) :
    (ImportAudit.fromMatchDirect s).map (fun x => execute x cs) =
      (loadGame s).map fun g => some ((trace spec g cs).map liftPair) := by
  rw [ImportAudit.from_match_spec]
  cases ok : loadGame s with
  | error => rfl
  | ok g => exact congrArg Except.ok (session_eq g (load_valid ok).1 cs)

theorem fresh (id : Nat) (s : Scores) (cs : List Request) :
    (RustLifecycle.initial id s).map (fun x => execute x cs) =
      (newFor id s).map fun g => some ((trace spec g cs).map liftPair) := by
  rw [RustSession.initial_eq]
  cases ok : newFor id s with
  | error => rfl
  | ok g => exact congrArg Except.ok (session_eq g (initial_valid ok) cs)

end Truco.ReviewedSession
