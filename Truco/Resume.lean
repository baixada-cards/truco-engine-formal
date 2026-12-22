import Truco.ReviewedSession

namespace Truco.Resume
open Engine RustSession

/-- Canonical form of a saved game. On valid live hands this is the identity;
on terminal hands it may clear the last raiser. -/
def canonical : Game → Game
  | .waiting d s => .waiting d s
  | .seated h => .seated h.normalize

theorem load_save (g : Game) (v : g.valid) :
    loadGame g.save = .ok (canonical g) := by
  cases g with
  | waiting d s =>
    simp [loadGame,newGame,Game.save,Game.hand,Game.score,Game.dealer,Pure.pure,Except.pure,Bind.bind,Except.bind,show validScores s = true from v,canonical]
  | seated h =>
    have u : Valid h := v
    obtain ⟨r,_,_⟩ := roundtrip u
    simp [canonical,loadGame,valid_scores u,Game.save,Game.hand,Game.dealer,Game.score,r,Bind.bind,Except.bind,
        Pure.pure,Except.pure,Hand.normalize,Hand.winner]

/-- Between hands no raw field changes, and a live hand already has a
canonical inventory and raise history. -/
theorem live_canonical (g : Game) (v : g.valid) (p : Seat)
    (act : g.actor = some p) : canonical g = g := by
  cases g with
  | waiting => rfl
  | seated h =>
    change h.actor = some p at act
    simp [canonical,normalize_live v act]

theorem canonical_valid (g : Game) (v : g.valid) : (canonical g).valid :=
  (load_valid (load_save g v)).1

theorem canonical_idem (g : Game) (v : g.valid) :
    canonical (canonical g) = canonical g := by
  cases g with
  | waiting => rfl
  | seated h =>
    have v' : Valid h.normalize := canonical_valid (.seated h) v
    have hands := hands_normal v'.unique
    change Game.seated h.normalize.normalize = Game.seated h.normalize
    congr 1
    change { h.normalize with hands := h.normalize.normalize.hands, last := h.normalize.normalize.last } = h.normalize
    rw [hands]
    have last : h.normalize.normalize.last = h.normalize.last := by
      cases ph : h.phase <;> by_cases k : h.stake = .one <;> simp [Hand.normalize,ph,k]
    rw [last]

/-- Exact equality of replies, except exports are compared in canonical form. -/
def canonicalReply : Reply → Reply
  | .saved s => .saved { s with current := s.current.map (fun e => { e with hand := e.hand.normalize }) }
  | other => other

def frameCanon (f : Except Error Reply × Game) :=
  (f.1.map canonicalReply, canonical f.2)

theorem export_canonical (g : Game) : canonicalReply (.saved g.save) =
    .saved (canonical g).save := by
  cases g <;> rfl

theorem terminal_observations (h : Hand) (v : Valid h) (w : Seat) (_ph : h.phase = .done w) :
    ((Game.seated h.normalize).view = (Game.seated h).view) ∧
    ∀ id, (Game.seated h.normalize).playerViewFor id = (Game.seated h).playerViewFor id := by
  have hands := hands_normal v.unique
  have e : (Game.seated h.normalize).view = (Game.seated h).view := normalized_view v
  refine ⟨e,?_⟩
  intro id
  match id with
  | 0 =>
    simp only [Game.playerViewFor,Game.playerView,Game.hand,e,Option.map,hands]
  | 1 =>
    simp only [Game.playerViewFor,Game.playerView,Game.hand,e,Option.map,hands]
  | _+2 => rfl

theorem terminal_step (h : Hand) (p : Seat) (a : Action) (w : Seat) (ph : h.phase = .done w) :
    h.step p a = .error .handOver := by
  simp [Hand.step,Hand.choices,Hand.actor,ph,Hand.reject,Hand.turnError]

theorem terminal_query (h : Hand) (p : Seat) (b : Bool) (w : Seat) (ph : h.phase = .done w) :
    h.query p b = .error .handOver := by
  simp [Hand.query,Hand.actor,Hand.turnError,ph]

theorem terminal_request (h : Hand) (v : Valid h) (w : Seat) (ph : h.phase = .done w)
    (req : Request) :
    frameCanon (commit (.seated h.normalize) (spec (.seated h.normalize) req)) =
    frameCanon (commit (.seated h) (spec (.seated h) req)) := by
  have vn : Valid h.normalize := canonical_valid (.seated h) v
  have phn : h.normalize.phase = .done w := ph
  have idem := canonical_idem (.seated h) v
  have nx : canonical (.seated h.normalize) = canonical (.seated h) := idem
  obtain ⟨views,priv⟩ := terminal_observations h v w ph
  cases req with
  | init d s =>
    cases e : newFor d s <;> simp [spec,update,Except.map,commit,frameCanon,nx,e]
  | restore s =>
    cases e : loadGame s <;> simp [spec,update,Except.map,commit,frameCanon,nx,e]
  | roundtrip =>
    have a := load_save (.seated h) v
    have b := load_save (.seated h.normalize) vn
    simp only [spec,a,b,update,Except.map,commit,frameCanon,canonicalReply,nx]
  | start t cs =>
    have eq : (Game.seated h.normalize).start t cs = (Game.seated h).start t cs := rfl
    simp only [spec,eq]
    cases (Game.seated h).start t cs <;> simp [update,Except.map,commit,frameCanon,nx]
  | act id a =>
    have eq (k : Hand) (p : Seat) (ph : k.phase = .done w) :
        (Game.seated k).step p a = .error .handOver := by
      simp [Game.step,Game.hand,terminal_step k p a w ph,Bind.bind,Except.bind]
    have equal (k : Hand) (ph : k.phase = .done w) :
        (Game.seated k).stepFor id a = .error .handOver := by
      match id with
      | 0 | 1 => exact eq k _ ph
      | _+2 => simp [Game.stepFor,Game.hand,Hand.turnError,Hand.actor,ph]
    simp [spec,equal _ ph,equal _ phn,update,Except.map,commit,frameCanon,nx]
  | current a =>
    have equal (k : Hand) (ph : k.phase = .done w) :
        (Game.seated k).stepCurrent a = .error .handOver := by
      simp [Game.stepCurrent,Game.current,Game.hand,Hand.actor,ph,Bind.bind,Except.bind]
    simp [spec,equal _ ph,equal _ phn,acted,Except.map,commit,frameCanon,nx]
  | query id b =>
    have eq (k : Hand) (p : Seat) (ph : k.phase = .done w) :
        (Game.seated k).query p b = .error .handOver := by
      simp [Game.query,Game.hand,terminal_query k p b w ph]
    have equal (k : Hand) (ph : k.phase = .done w) :
        queryFor (.seated k) id b = .error .handOver := by
      match id with
      | 0 | 1 => exact eq k _ ph
      | _+2 => simp [queryFor,Game.hand,Hand.turnError,Hand.actor,ph]
    simp [spec,equal _ ph,equal _ phn,menu,Except.map,commit,frameCanon,nx]
  | queryCurrent b =>
    have equal (k : Hand) (ph : k.phase = .done w) :
        (Game.seated k).queryCurrent b = .error .handOver := by
      simp [Game.queryCurrent,Game.current,Game.hand,Hand.actor,ph,Bind.bind,Except.bind]
    simp [spec,equal _ ph,equal _ phn,menu,Except.map,commit,frameCanon,nx]
  | publicView =>
    simp [spec,RustViews.matchRecord,views,commit,frameCanon,Except.map,canonicalReply,nx]
  | playerView id =>
    simp only [spec,priv]
    cases (Game.seated h).playerViewFor id <;>
      simp [Except.map,commit,frameCanon,canonicalReply,nx]
  | exportState =>
    simp [spec,commit,frameCanon,Except.map,export_canonical,nx]

theorem canonical_request (g : Game) (v : g.valid) (req : Request) :
    frameCanon (commit (canonical g) (spec (canonical g) req)) =
    frameCanon (commit g (spec g req)) := by
  cases g with
  | waiting => rfl
  | seated h =>
    change frameCanon (commit (.seated h.normalize) (spec (.seated h.normalize) req)) = _
    cases ph : h.phase with
    | done w => exact terminal_request h v w ph req
    | play =>
      have act : h.actor = some h.cardTurn := by simp [Hand.actor,ph]
      rw [normalize_live v act]
    | pending o =>
      have act : h.actor = some (!o.bySeat) := by simp [Hand.actor,ph]
      rw [normalize_live v act]
    | decision p =>
      have act : h.actor = some p := by simp [Hand.actor,ph]
      rw [normalize_live v act]

theorem same_frame (g y : Game) (vg : g.valid) (vy : y.valid)
    (eq : canonical g = canonical y) (req : Request) :
    frameCanon (commit g (spec g req)) = frameCanon (commit y (spec y req)) := by
  rw [← canonical_request g vg,← canonical_request y vy,eq]

theorem same_trace (g y : Game) (vg : g.valid) (vy : y.valid)
    (eq : canonical g = canonical y) (rs : List Request) :
    (trace spec g rs).map frameCanon = (trace spec y rs).map frameCanon := by
  induction rs generalizing g y with
  | nil => rfl
  | cons req rs ih =>
    have frame := same_frame g y vg vy eq req
    have goodg := (call_eq g vg req).2
    have goody := (call_eq y vy req).2
    have eq' := congrArg Prod.snd frame
    simp only [trace,List.map_cons]
    rw [frame,ih _ _ goodg goody eq']

open RustMatchModel

/-- Canonicalize the model's internal state using its match fields. On encoded
valid games this coincides with the canonical projection of the Lean state. -/
def fromModel (x : State) : Game :=
  match x.current with
  | none => .waiting x.nextDealer x.score
  | some (h,_) => .seated h

def modelFrame (f : Except Error Reply × State) :=
  frameCanon (f.1,fromModel f.2)

theorem model_frame_eq (f : Except Error Reply × Game) :
    modelFrame (liftPair f) = frameCanon f := by
  obtain ⟨r,g⟩ := f
  cases g <;> rfl

/-- A save can be loaded before any finite sequence of typed API requests.
Replies, including errors and views, and all poststates agree after
canonicalization. Raw save replies are compared after normalizing their hand. -/
theorem resume_rust (g : Game) (v : g.valid) (rs : List Request) :
    (load (RustViews.rustMatchExport (encode g))).map
      (fun x => (trace rust x rs).map modelFrame) =
    .ok ((trace rust (encode g) rs).map modelFrame) := by
  rw [RustViews.match_export g v,load_eq,load_save g v]
  simp only [Except.map]
  rw [(session (canonical g) (canonical_valid g v) rs).1,(session g v rs).1,
    List.map_map,List.map_map]
  simp only [Function.comp_def,model_frame_eq]
  exact congrArg Except.ok (same_trace (canonical g) g (canonical_valid g v) v (canonical_idem g v) rs)

/-- The checked dispatcher, including its outer source-review status, also
produces the same canonical observation and state sequence after loading. -/
theorem resume_reviewed (g : Game) (v : g.valid) (rs : List Request) :
    (ImportAudit.fromMatchDirect (RustViews.rustMatchExport (encode g))).map
      (fun x => (ReviewedSession.execute x rs).map (List.map modelFrame)) =
    .ok ((ReviewedSession.execute (encode g) rs).map (List.map modelFrame)) := by
  rw [RustViews.match_export g v,ImportAudit.from_match_spec,load_save g v]
  simp only [Except.map]
  rw [ReviewedSession.session_eq (canonical g) (canonical_valid g v) rs,ReviewedSession.session_eq g v rs]
  simp only [Option.map,List.map_map,Function.comp_def,model_frame_eq]
  exact congrArg (fun fs => Except.ok (some fs)) (same_trace (canonical g) g (canonical_valid g v) v (canonical_idem g v) rs)

/-- For live resumptions, equality is exact, including raw exports and
the cached internal state. -/
theorem resume_rust_live (g : Game) (v : g.valid) (p : Seat)
    (act : g.actor = some p) (rs : List Request) :
    (load (RustViews.rustMatchExport (encode g))).map (fun x => trace rust x rs) =
    .ok (trace rust (encode g) rs) := by
  rw [RustViews.match_export g v,load_eq,load_save g v,live_canonical g v p act]
  rfl

theorem resume_reviewed_live (g : Game) (v : g.valid) (p : Seat)
    (act : g.actor = some p) (rs : List Request) :
    (ImportAudit.fromMatchDirect (RustViews.rustMatchExport (encode g))).map
      (fun x => ReviewedSession.execute x rs) =
    .ok (ReviewedSession.execute (encode g) rs) := by
  rw [RustViews.match_export g v,ImportAudit.from_match_spec,load_save g v,live_canonical g v p act]
  rfl

end Truco.Resume
