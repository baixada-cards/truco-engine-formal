import TrucoRust
import Truco.RustMatchEquivalence
import Truco.Replay
import Truco.VerifiedMenu

/-! Restricted interpretation of the record construction and iterator operations
in Engine and Match views. Rust vectors are lists and typed hands have at most
one current play. The serialized representation is outside this module. -/
namespace Truco.RustViews

open Engine RustTransitionModel

structure PublicHand where
  nextPlayer : Option Seat
  handValue : Stake
  handWinner : Option Seat
  matchWinner : Option Seat
  score : Scores
  completed : List (Seat × Option Seat)
  currentLeader : Seat
  currentPlays : List (Seat × Bool × Option Card)
  pendingRaise : Option Offer
  lastRaisedBy : Option Seat
  pendingDecision : Option Seat

def rustPlay (p : Play) : Seat × Bool × Option Card :=
  (p.player, p.down, if p.down then none else some p.card.face)

def rustPublic (h : Hand) (c : Caches) : PublicHand :=
  ⟨c.next,h.stake,c.handWinner,c.matchWinner,h.score,
    h.rounds.map (fun r => (r.leader,r.winner)),c.leader,h.lead.toList.map rustPlay,
    (match h.phase with | .pending o => some o | _ => none),
    (if h.stake.points == 1 && (match h.phase with | .pending _ => false | _ => true)
     then none else h.last),
    (match h.phase with | .decision p => some p | _ => none)⟩

def visiblePlay (p : Seen) : Seat × Bool × Option Card :=
  (p.1,p.2.isNone,p.2)

def publicRecord (v : Public) : PublicHand :=
  ⟨v.actor,v.stake,(match v.phase with | .done p => some p | _ => none),
    champion v.score,v.score,v.rounds,v.leader,v.lead.toList.map visiblePlay,
    (match v.phase with | .pending o => some o | _ => none),
    v.last,(match v.phase with | .decision p => some p | _ => none)⟩

theorem play_projection (p : Play) : rustPlay p = visiblePlay p.seen := by
  cases p with
  | mk player card down => cases down <;> rfl

theorem hand_public (h : Hand) (v : Valid h) :
    rustPublic h (cached h) = publicRecord h.publicView := by
  rw [RustTransitionEquivalence.cache_fields h v]
  cases ph : h.phase <;> cases k : h.stake <;>
    simp [rustPublic,publicRecord,Hand.publicView,Hand.publicLast,ph,k,Stake.points,Hand.winner,List.map_map,
    play_projection,Function.comp_def]
  all_goals cases h.lead <;> simp [play_projection] <;> rfl

abbrev PrivateHand := PublicHand × List Held

def seatOf (p : Nat) : Except Error Seat :=
  match p with
  | 0 => .ok true
  | 1 => .ok false
  | _ => .error .invalidPlayer

def rustPrivate (h : Hand) (c : Caches) (id : Nat) : Except Error PrivateHand := do
  let p ← seatOf id
  return (rustPublic h c,h.hands p)

def leanPrivate (h : Hand) (id : Nat) : Except Error PrivateHand :=
  match id with
  | 0 => .ok (publicRecord (h.playerView true).1,(h.playerView true).2)
  | 1 => .ok (publicRecord (h.playerView false).1,(h.playerView false).2)
  | _ => .error .invalidPlayer

theorem hand_private (h : Hand) (v : Valid h) (id : Nat) :
    rustPrivate h (cached h) id = leanPrivate h id := by
  cases id with
  | zero => simp [rustPrivate,seatOf,leanPrivate,Hand.playerView,hand_public h v,Functor.map,Except.map]
  | succ id =>
    cases id <;> simp [rustPrivate,seatOf,leanPrivate,Hand.playerView,hand_public h v,Functor.map,Except.map]

abbrev PublicMatch :=
  Scores × Option Seat × Seat × Option Seat × Bool × Option PublicHand

def rustMatchPublic (x : RustMatchModel.State) : PublicMatch :=
  (x.score,x.winner,x.nextDealer,x.current.bind (fun (_,c) => c.next),
    x.current.any (fun (_,c) => !c.handWinner.isSome),
    x.current.map (fun (h,c) => rustPublic h c))

def matchRecord (g : Game) : PublicMatch :=
  let (s,w,d,a,live,h) := g.view
  (s,w,d,a,live,h.map publicRecord)

theorem match_public (g : Game) (v : g.valid) :
    rustMatchPublic (RustMatchModel.encode g) = matchRecord g := by
  cases g with
  | waiting d s =>
    simp [rustMatchPublic,RustMatchModel.encode,matchRecord,Game.view,Game.hand,
      Game.score,Game.dealer,Game.actor,RustEquivalence.score_winner]
  | seated h =>
    have vh := hand_public h v
    have live : (!h.winner.isSome) = h.actor.isSome := by
      cases ph : h.phase <;> simp [Hand.winner,Hand.actor,ph]
    simp [rustMatchPublic,RustMatchModel.encode,matchRecord,Game.view,Game.hand,
      Game.score,Game.dealer,Game.actor,RustEquivalence.score_winner,vh,
      live,RustTransitionEquivalence.cache_fields h v]
    rw [← RustTransitionEquivalence.cache_fields h v,vh]

abbrev PrivateMatch := Seat × PublicMatch × Option (List Held)

-- The nested optional private hand in Rust is represented by its
-- public component in PublicMatch and its owner-only vector here.
def rustMatchPrivate (x : RustMatchModel.State) (id : Nat) : Except Error PrivateMatch := do
  let p ← seatOf id
  let own := x.current.map (fun (h,_) => h.hands p)
  return (p,rustMatchPublic x,own)

def repackagePrivate
    (v : Seat × (Scores × Option Seat × Seat × Option Seat × Bool × Option Public) ×
      Option (List Held)) : PrivateMatch :=
  let (p,(s,w,d,a,live,h),own) := v
  (p,(s,w,d,a,live,h.map publicRecord),own)

theorem match_private (g : Game) (v : g.valid) (id : Nat) :
    rustMatchPrivate (RustMatchModel.encode g) id =
      (g.playerViewFor id).map repackagePrivate := by
  have eq := match_public g v
  cases id with
  | zero =>
    change Except.ok (true,rustMatchPublic (RustMatchModel.encode g),_) = _
    rw [eq]
    cases g <;> rfl
  | succ id =>
    cases id with
    | zero =>
      change Except.ok (false,rustMatchPublic (RustMatchModel.encode g),_) = _
      rw [eq]
      cases g <;> rfl
    | succ n => rfl

def rustExport (h : Hand) (c : Caches) : Export :=
  ⟨h,c.leader,c.next,c.matchWinner⟩

def rustMatchExport (x : RustMatchModel.State) : SavedGame :=
  ⟨x.nextDealer,x.score,x.winner,x.current.map (fun (h,c) => rustExport h c)⟩

theorem hand_export (h : Hand) (v : Valid h) :
    rustExport h (cached h) = h.save := by
  rw [RustTransitionEquivalence.cache_fields h v]
  rfl

theorem match_export (g : Game) (v : g.valid) :
    rustMatchExport (RustMatchModel.encode g) = g.save := by
  cases g with
  | waiting d s =>
    simp [rustMatchExport,RustMatchModel.encode,Game.save,Game.hand,RustEquivalence.score_winner]
  | seated h =>
    simp [rustMatchExport,RustMatchModel.encode,Game.save,Game.hand,RustEquivalence.score_winner,
      hand_export h v]


/- These witnesses capture each entire body, including exact field names,
iterator order, face visibility branch and early seat guard. The fixed offsets identify the expected signatures in the real source.
The kernel compares the exact signatures and bodies.
The interpretation of these Rust idioms remains a reviewed translation. -/
namespace Source
open VerifiedDispatch

/-- A fixed source offset is a locator only. The kernel compares every
character from the full signature through the method's closing delimiter. -/
def checkBody (source : String) (offset : Nat) (header body : String) : Bool :=
  let expected := (header ++ body ++ "\n    }").toList
  (source.toList.drop offset).take expected.length == expected

def matchSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/game_match.rs")

/-- Earlier constructor edits shift the unchanged view methods by 18
characters in engine.rs and 104 in game_match.rs. Check the complete
group at one common offset for each file. -/
def atLayout (source : String) (shift : Nat) (methods : List (Nat × String × String)) : Bool :=
  methods.all (fun (offset,header,body) => checkBody source (offset - shift) header body)

def layouts (source : String) (shift : Nat) (methods : List (Nat × String × String)) : Bool :=
  atLayout source 0 methods || atLayout source shift methods

def engineBodies : List (Nat × String × String) := [
  (7233,r#"
    pub fn public_state(&self) -> PublicState {
"#,r#"        PublicState {
            next_player: self.state.next_player,
            hand_value: self.state.hand_value,
            hand_winner: self.hand_winner,
            match_winner: self.match_winner,
            score: self.state.score.clone(),
            completed_rounds: self
                .state
                .completed_rounds
                .iter()
                .map(|round| PublicCompletedRound {
                    leader: round.leader,
                    winner: round.winner,
                })
                .collect(),
            current_round: PublicRound {
                leader: self.state.current_round.leader,
                plays: self
                    .state
                    .current_round
                    .plays
                    .iter()
                    .map(|play| PublicPlay {
                        player: play.player,
                        visibility: play.visibility,
                        card: match play.visibility {
                            Visibility::Up => Some(PublicCard {
                                rank: play.card.rank,
                                suit: play.card.suit,
                            }),
                            Visibility::Down => None,
                        },
                    })
                    .collect(),
            },
            pending_raise: self.state.pending_raise.clone(),
            last_raised_by: if self.state.hand_value == 1 && self.state.pending_raise.is_none() {
                None
            } else {
                self.state.last_raised_by
            },
            pending_decision: self
                .state
                .pending_decision
                .as_ref()
                .map(|decision| PublicDecision {
                    kind: decision.kind,
                    player: decision.player,
                }),
        }"#),
  (9346,r#"
    pub fn player_view(&self, player: Player) -> Result<PlayerHandView, EngineError> {
"#,r#"        if !matches!(player, 0 | 1) {
            return Err(EngineError::InvalidPlayer);
        }

        Ok(PlayerHandView {
            public_state: self.public_state(),
            hand: self.state.hands.player(player).to_vec(),
        })"#),
  (9687,r#"
    pub fn export_state(&self) -> EngineState {
"#,r#"        EngineState {
            state: self.state.clone(),
            hand_winner: self.hand_winner,
            match_winner: self.match_winner,
        }"#),
  (5308,r#"
    pub fn current_player(&self) -> Option<Player> {
"#,r#"        self.state.next_player"#),
  (5565,r#"
    pub fn is_hand_over(&self) -> bool {
"#,r#"        self.hand_winner.is_some()"#)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem engineBodies_checked :
    layouts engineSource 18 engineBodies = true := by decide

def matchBodies : List (Nat × String × String) := [
  (3398,r#"
    pub fn public_view(&self) -> MatchSnapshot {
"#,r#"        MatchSnapshot {
            score: self.score.clone(),
            winner: self.winner,
            next_dealer: self.next_dealer,
            current_player: self.current_player(),
            hand_in_progress: self
                .current_hand
                .as_ref()
                .is_some_and(|hand| !hand.is_hand_over()),
            hand: self.current_hand.as_ref().map(Engine::public_state),
        }"#),
  (3876,r#"
    pub fn player_view(&self, player: Player) -> Result<PlayerMatchView, EngineError> {
"#,r#"        if !matches!(player, 0 | 1) {
            return Err(EngineError::InvalidPlayer);
        }

        Ok(PlayerMatchView {
            player,
            score: self.score.clone(),
            winner: self.winner,
            next_dealer: self.next_dealer,
            current_player: self.current_player(),
            hand_in_progress: self
                .current_hand
                .as_ref()
                .is_some_and(|hand| !hand.is_hand_over()),
            hand: self
                .current_hand
                .as_ref()
                .map(|hand| hand.player_view(player))
                .transpose()?,
        })"#),
  (4612,r#"
    pub fn export_state(&self) -> MatchState {
"#,r#"        MatchState {
            next_dealer: self.next_dealer,
            score: self.score.clone(),
            winner: self.winner,
            current_hand: self.current_hand.as_ref().map(Engine::export_state),
        }"#),
  (3270,r#"
    pub fn current_player(&self) -> Option<Player> {
"#,r#"        self.current_hand.as_ref().and_then(Engine::current_player)"#)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem matchBodies_checked :
    layouts matchSource 104 matchBodies = true := by decide

def selectorBodies : List (Nat × String × String) := [
  (2303,r#"
    pub fn player(&self, player: Player) -> &[Card] {
"#,r#"        match player {
            0 => &self.zero,
            1 => &self.one,
            _ => &[],
        }"#)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem selectorBodies_checked :
    selectorBodies.all (fun (offset,header,body) =>
      checkBody VerifiedMenu.stateSource offset header body) = true := by decide


def checks (engine matchText state : String) : Bool :=
  layouts engine 18 engineBodies &&
  layouts matchText 104 matchBodies &&
  selectorBodies.all (fun (offset,header,body) =>
    checkBody state offset header body)

theorem checks_source : checks engineSource matchSource VerifiedMenu.stateSource = true := by
  simp only [checks,engineBodies_checked,matchBodies_checked,selectorBodies_checked,Bool.and_self]

end Source

/-- Only a source tree passing all view and export body witnesses is admitted
to this projection. Parsing and interpreting method bodies beyond those exact
witnesses is deliberately unsupported. -/
def checkedView (engine matchText state : String) (x : RustMatchModel.State) (id : Nat) :
    Option (PublicMatch × Except Error PrivateMatch × SavedGame) :=
  if Source.checks engine matchText state then
    some (rustMatchPublic x,rustMatchPrivate x id,rustMatchExport x)
  else none

theorem source_view (g : Game) (v : g.valid) (id : Nat) :
    checkedView VerifiedDispatch.engineSource Source.matchSource VerifiedMenu.stateSource
      (RustMatchModel.encode g) id =
    some (matchRecord g,(g.playerViewFor id).map repackagePrivate,g.save) := by
  simp [checkedView,Source.checks_source,match_public g v,match_private g v,match_export g v]

/-- Public record projection and own hand do not change when a spectator's
opponent has a different private inventory. Validity assumptions concern
the two typed cache representations, not reachability of this edit. -/
theorem opponent_inventory (h : Hand) (q : Seat) (cs : List Held)
    (v : Valid h) (v' : Valid {h with hands := replace h.hands (!q) cs}) :
    rustPrivate {h with hands := replace h.hands (!q) cs}
      (cached {h with hands := replace h.hands (!q) cs}) (if q then 0 else 1) =
    rustPrivate h (cached h) (if q then 0 else 1) := by
  rw [hand_private _ v',hand_private _ v]
  cases q <;> rfl

/-- A concealed card carries no identity or rank into the public play
record, even when the two cards have different faces. -/
theorem hidden_play (p : Seat) (a b : Held) :
    rustPlay ⟨p,a,true⟩ = rustPlay ⟨p,b,true⟩ := rfl

theorem hidden_action (h : Hand) (p : Seat) (a b : Held)
    (va : Valid (h.put p a true)) (vb : Valid (h.put p b true)) :
    rustPrivate (h.put p a true) (cached (h.put p a true)) (if !p then 0 else 1) =
    rustPrivate (h.put p b true) (cached (h.put p b true)) (if !p then 0 else 1) := by
  rw [hand_private _ va,hand_private _ vb]
  have obs := hidden_choice h p a b
  have state := congrArg (fun x => (x.1.2.1,x.2.1)) obs
  cases p <;> simp [observe,Hand.table,leanPrivate,Hand.playerView] at state ⊢ <;>
    simp [state.1,state.2]

/-- Project the Rust snapshot, own hand and legal query to the observable
information actually furnished at each step. Rust omits earlier visible
plays and the turnup; those are present in the richer Lean transcript. -/
def rustObserved (h : Hand) (q : Seat) :=
  (rustPublic h (cached h), h.hands q,
    match RustTransitionModel.legal h q with | .ok as => as | .error _ => [])

def observationRecord (h : Hand) (q : Seat) :=
  let (table,own,menu) := observe h q
  (publicRecord table.2.1,own,menu)

theorem observation_projection (h : Hand) (q : Seat) (v : Valid h) :
    rustObserved h q = observationRecord h q := by
  unfold rustObserved observationRecord observe Hand.table
  rw [hand_public h v,RustTransitionEquivalence.legal_actions h q v]
  by_cases active : h.actor = some q
  · simp [Hand.query,active]
  · simp [Hand.query,active,Hand.legal,Hand.choices]

def rustFrame (q : Seat) (entry : Command × Game) :=
  let own := match entry.1 with
    | .act p a => if p = q then some a else none
    | .start .. => none
  (own,entry.2.hand.map (fun h => rustObserved h q))

def projectFrame
    (frame : Option Action × Option ((Card × Public × List Seen) × List Held × List Action)) :=
  (frame.1,frame.2.map (fun (table,own,menu) => (publicRecord table.2.1,own,menu)))

theorem frame_projection (q : Seat) (entry : Command × Game) (v : entry.2.valid) :
    rustFrame q entry = projectFrame (Engine.frame q entry.1 entry.2) := by
  obtain ⟨c,g⟩ := entry
  cases g with
  | waiting d s => rfl
  | seated h =>
    simp [rustFrame,projectFrame,Engine.frame,Game.hand,observation_projection h q v,
      observationRecord]
    rfl

theorem transcript_projection (q : Seat) (log : List (Command × Game))
    (valid : ∀ e ∈ log, e.2.valid) :
    log.map (rustFrame q) = (Engine.transcript q log).map projectFrame := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,Engine.transcript]
    rw [frame_projection q e (valid e (by simp))]
    congr 1
    exact ih (fun e mem => valid e (by simp [mem]))

end Truco.RustViews
