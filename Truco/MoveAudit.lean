import TrucoRust
import Truco.RustContract
import Truco.VerifiedRulesScore

/-! Additional checks for the rules helpers and literal stores reached by the
engine's eight action handlers. The library operations have their ordinary
typed Rust interpretations, as in the preceding source interpreters. -/
namespace Truco.MoveAudit
open Engine

namespace Rules

def ruleTokens := VerifiedRules.lex VerifiedRulesScore.rulesSource

/-- An exact signature and balanced method body, with the lexer excluding
comments and quoted literals, are required by this checker. -/
def checkedBody (signature body : String) : Bool :=
  match ruleTokens, VerifiedRules.lex signature, VerifiedRules.lex body with
  | some ts, some header, some expected => VerifiedRules.blockAfter header ts == some expected
  | _, _, _ => false

def compareFaceChecked : Bool := checkedBody
  "fn compare_face_up_cards(turnup: &Turnup, first: &Card, second: &Card) -> Ordering"
  "let first_is_manilha = first.is_manilha(turnup);
   let second_is_manilha = second.is_manilha(turnup);
   match (first_is_manilha, second_is_manilha) {
      (true, false) => Ordering::Greater,
      (false, true) => Ordering::Less,
      (true, true) => first.suit.manilha_strength().cmp(&second.suit.manilha_strength()),
      (false, false) => first.rank.index().cmp(&second.rank.index()),
   }"

def comparePlaysChecked : Bool := checkedBody
  "pub(crate) fn compare_plays(turnup: &Turnup, first: &PlayedCard, second: &PlayedCard,) -> Option<Player>"
  "match (first.visibility, second.visibility) {
      (Visibility::Down, Visibility::Down) => None,
      (Visibility::Down, Visibility::Up) => Some(second.player),
      (Visibility::Up, Visibility::Down) => Some(first.player),
      (Visibility::Up, Visibility::Up) => {
          match compare_face_up_cards(turnup, &first.card, &second.card) {
              Ordering::Greater => Some(first.player),
              Ordering::Less => Some(second.player),
              Ordering::Equal => None,
          }
      }
   }"

def winnerChecked : Bool := checkedBody
  "pub(crate) fn decide_hand_winner(rounds: &[CompletedRound], first_round_leader: Player,) -> Option<Player>"
  "let wins_zero = rounds.iter().filter(|round| round.winner == Some(0)).count();
   let wins_one = rounds.iter().filter(|round| round.winner == Some(1)).count();
   if wins_zero >= 2 { return Some(0); }
   if wins_one >= 2 { return Some(1); }
   if rounds.len() >= 2 {
       if wins_zero == 1 && wins_one == 0 && rounds.iter().any(|round| round.winner.is_none()) {
           return Some(0);
       }
       if wins_one == 1 && wins_zero == 0 && rounds.iter().any(|round| round.winner.is_none()) {
           return Some(1);
       }
   }
   if rounds.len() == 3 {
       if wins_zero == 1 && wins_one == 1 { return rounds.iter().find_map(|round| round.winner); }
       return Some(first_round_leader);
   }
   None"

def expectedLeaderChecked : Bool := checkedBody
  "pub(crate) fn expected_round_leader(dealer: Player, completed_rounds: &[CompletedRound]) -> Player"
  "if let Some(last_round) = completed_rounds.last() {
       last_round.winner.unwrap_or(last_round.leader)
   } else { other_player(dealer) }"

def firstLeaderChecked : Bool := checkedBody
  "pub(crate) fn first_round_leader(dealer: Player, completed_rounds: &[CompletedRound]) -> Player"
  "completed_rounds.first().map(|round| round.leader).unwrap_or_else(|| other_player(dealer))"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem rules_checked : compareFaceChecked = true ∧ comparePlaysChecked = true ∧
    winnerChecked = true ∧ expectedLeaderChecked = true ∧ firstLeaderChecked = true := by decide

open VerifiedRules

/-- Evaluate the calls to Card::is_manilha, Rank::index and
Suit::manilha_strength through the kernel-checked source tables. -/
def face (t : Rank) (a b : Card) : Option Result := do
  let manilha ← sourceAt nextTable t.val
  match decide (a.rank.val = manilha), decide (b.rank.val = manilha) with
  | true, false => some .win
  | false, true => some .lose
  | true, true => return trick (← sourceAt suitTable a.suit.val) (← sourceAt suitTable b.suit.val)
  | false, false => return trick (← sourceAt rankTable a.rank.val) (← sourceAt rankTable b.rank.val)

theorem face_eval (t : Rank) (a b : Card) : face t a b = some (RustExtracted.compareFaceUp t a b) := by
  unfold face
  rw [source_next]
  by_cases first : a.rank = RustExtracted.nextRank t <;>
    by_cases second : b.rank = RustExtracted.nextRank t <;>
    simp [Fin.val_inj,RustExtracted.compareFaceUp,RustExtracted.isManilha,first,second,source_rank,source_suit]

def plays (t : Rank) (a b : Play) : Option (Option Seat) :=
  match a.down,b.down with
  | true,true => some none
  | true,false => some (some b.player)
  | false,true => some (some a.player)
  | false,false => (face t a.card.face b.card.face).map fun
    | .win => some a.player
    | .lose => some b.player
    | .tie => none

def checkedCompare (t : Rank) (a b : Play) : Option (Option Seat) :=
  if compareFaceChecked && comparePlaysChecked then plays t a b else none

theorem checked_compare (t : Rank) (a b : Play) :
    checkedCompare t a b = some (comparePlays t a b) := by
  rw [← RustEquivalence.compare_plays]
  simp only [checkedCompare,rules_checked.1,rules_checked.2.1,Bool.and_self,↓reduceIte]
  unfold plays RustExtracted.compare
  cases a.down <;> cases b.down <;> simp [face_eval]
  cases RustExtracted.compareFaceUp t a.card.face b.card.face <;> rfl

/-- Sequential early returns of the Rust scorecard, without duplicating
the final three-round branch across the two paths of the earlier guard. -/
def winner (first : Seat) (rounds : List (Option Seat)) : Option Seat :=
  let winsZero := (rounds.filter (· == some true)).length
  let winsOne := (rounds.filter (· == some false)).length
  if winsZero ≥ 2 then some true
  else if winsOne ≥ 2 then some false
  else if rounds.length ≥ 2 ∧ winsZero = 1 ∧ winsOne = 0 ∧ rounds.any Option.isNone then some true
  else if rounds.length ≥ 2 ∧ winsOne = 1 ∧ winsZero = 0 ∧ rounds.any Option.isNone then some false
  else if rounds.length = 3 then
    if winsZero = 1 ∧ winsOne = 1 then rounds.findSome? id else some first
  else none

theorem winner_model (first : Seat) (rounds : List (Option Seat)) :
    winner first rounds = RustExtracted.winner first rounds := by
  unfold winner RustExtracted.winner
  by_cases two : rounds.length ≥ 2 <;> simp [two,and_assoc]

def checkedWinner (first : Seat) (rounds : List Round) : Option (Option Seat) :=
  if winnerChecked then some (winner first (rounds.map Round.winner)) else none

theorem checked_winner (first : Seat) (rounds : List Round) (bound : rounds.length ≤ 3) :
    checkedWinner first rounds = some (outcome first (rounds.map Round.winner)) := by
  simp only [checkedWinner,rules_checked.2.2.1,↓reduceIte,winner_model]
  rw [RustEquivalence.hand_winner]
  simpa using bound

def checkedExpectedLeader (h : Hand) : Option Seat :=
  if expectedLeaderChecked then some (RustExtracted.expectedLeader h.dealer h.rounds) else none

def checkedFirstLeader (h : Hand) : Option Seat :=
  if firstLeaderChecked then some (RustExtracted.firstLeader h.dealer h.rounds) else none

theorem checked_expected_leader (h : Hand) : checkedExpectedLeader h = some h.leader := by
  simp [checkedExpectedLeader,rules_checked.2.2.2.1,RustEquivalence.expected_leader]

theorem checked_first_leader (h : Hand) (v : Valid h) : checkedFirstLeader h = some (!h.dealer) := by
  simp [checkedFirstLeader,rules_checked.2.2.2.2,RustEquivalence.first_leader_consistent h v.board.chain]

end Rules

namespace HandStores

open RustTransitionModel RustTransitionEquivalence VerifiedResponse

/-- All five redundant Rust stores, with the values from the parsed card
mutation and the original leader retained across the method call. -/
def playCaches (h : Hand) (m : RustPlayExtracted.Mutation) : Caches :=
  ⟨m.next,m.leader,(cached h).first,m.hand.winner,m.matchWinner⟩

theorem play_caches (h : Hand) (p : Seat) (id : String) (down : Bool) (v : Valid h)
    (turn : h.actor = some p) :
    (VerifiedPlay.parseSource VerifiedDispatch.engineSource).map (fun pr =>
      (VerifiedPlay.eval pr h p id down).map (fun m => (m.hand,playCaches h m))) =
    some ((h.step p (.card id down)).map (fun g => (g,cached g))) := by
  rw [VerifiedPlay.parsed_engine_source]
  change some ((VerifiedPlay.eval VerifiedPlay.actualProgram h p id down).map _) = _
  rw [VerifiedPlay.compile_correct,VerifiedPlay.actual_model]
  have result := RustPlayEquivalence.play_step h p id down v turn
  cases e : RustPlayExtracted.applyPlay h p id down with
  | error err =>
    simp [e,Except.map] at result
    rw [← result]
    rfl
  | ok m =>
    have ⟨leader,next,winner⟩ := RustPlayEquivalence.play_cache h p id down turn m e
    simp [e,Except.map] at result
    rw [← result]
    have gvalid := valid_step v result.symm
    have dealer := (conservation result.symm).2.2
    simp [Except.map,playCaches,cache_fields h v,cache_fields m.hand gvalid,leader,next,winner,dealer]

/-- Do not discard the cache returned by the literal pending-offer stores. -/
def rawOffer (h : Hand) (p : Seat) (to : Nat) : Except Error (Hand × Caches) :=
  (VerifiedOffer.rawEvalOffer VerifiedOffer.actualOffer h p to).bind
    (RustOfferCreation.materialize h (cached h))

def checkedOffer (h : Hand) (p : Seat) (to : Nat) : Option (Except Error (Hand × Caches)) :=
  if VerifiedOffer.recognizes VerifiedDispatch.engineSource VerifiedOffer.actualOffer &&
      VerifiedOffer.recognizesHelper VerifiedDispatch.engineSource VerifiedOffer.freshHeader VerifiedOffer.freshRender &&
      VerifiedOffer.recognizesHelper VerifiedDispatch.engineSource VerifiedOffer.counterHeader VerifiedOffer.counterRender &&
      VerifiedOffer.matchTargetDeclaration VerifiedOffer.librarySource then some (rawOffer h p to) else none

theorem ensured (h : Hand) (p : Seat) (v : Valid h) (turn : h.actor = some p) :
    ensureActive h p = .ok () := by
  rw [← RustDispatch.guard_eq]
  simp [RustDispatch.guardTurn,cache_fields h v,turn]
  cases ph : h.phase <;> simp [Hand.actor,Hand.winner,ph] at *

theorem offer_caches (h : Hand) (p : Seat) (to : Nat) (v : Valid h)
    (turn : h.actor = some p) :
    checkedOffer h p to = some ((h.step p (.raiseTo to)).map fun g => (g,cached g)) := by
  have live : h.winner = none := by cases ph : h.phase <;> simp [Hand.actor,Hand.winner,ph] at *
  unfold checkedOffer rawOffer
  simp only [VerifiedOffer.checked_engine_offer,VerifiedOffer.checked_fresh_helper,
    VerifiedOffer.checked_counter_helper,VerifiedOffer.checked_match_target,Bool.and_self,↓reduceIte]
  rw [VerifiedOffer.raw_eval_eq _ _ _ _ live,VerifiedOffer.actual_plan_eq]
  change some (RustOfferCreation.applyBody h (cached h) p to) = _
  rw [RustOfferCreation.apply_body_eq]
  have stepEq := apply_action h p (.raiseTo to) v
  simp only [RustTransitionModel.apply,ensured h p v turn] at stepEq
  rw [stepEq]
  cases e : h.step p (.raiseTo to) with
  | error err => rfl
  | ok g => simp [Except.map,cache_update h g p (.raiseTo to) v e]

/-! At the combined dispatcher boundary, retain every raw field independent
of whether that field was assigned by the particular handler. -/

structure Static where
  dealer : Seat
  turnup : Card
  hands : Hands
  rounds : List Round
  last : Option Seat
  first : Seat

def retained (h : Hand) (first : Seat) : Static :=
  ⟨h.dealer,h.turnup,h.hands,h.rounds,h.last,first⟩

def stateWith (h : Hand) (c : Caches) : State :=
  { fields h with leader := c.leader, next := c.next, winner := c.handWinner, matchWinner := c.matchWinner }

def packed (h : Hand) (c : Caches) : Static × State :=
  (retained h c.first, stateWith h c)

def expected (h : Hand) : Static × State :=
  (retained h (!h.dealer), fields h)

theorem packed_eq (h : Hand) (v : Valid h) : packed h (cached h) = expected h := by
  simp [packed,expected,stateWith,fields,cache_fields h v,RustEquivalence.score_winner]

private theorem good_result (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    ((h.step p a).map (fun g => (g,cached g))).map (fun pair => packed pair.1 pair.2) =
      (h.step p a).map expected := by
  cases e : h.step p a with
  | error err => rfl
  | ok g => simp [Except.map,packed_eq g (valid_step v e)]

private theorem packed_play (h : Hand) (p : Seat) (id : String) (down : Bool) (v : Valid h)
    (turn : h.actor = some p) :
    (VerifiedPlay.parseSource VerifiedDispatch.engineSource).map (fun pr =>
      (VerifiedPlay.eval pr h p id down).map (fun m => packed m.hand (playCaches h m))) =
      some ((h.step p (.card id down)).map expected) := by
  have e := play_caches h p id down v turn
  rw [VerifiedPlay.parsed_engine_source] at e ⊢
  change some ((VerifiedPlay.eval VerifiedPlay.actualProgram h p id down).map _) = _ at e ⊢
  rw [← good_result h p (.card id down) v,← Option.some.inj e]
  cases VerifiedPlay.eval VerifiedPlay.actualProgram h p id down <;> rfl

private theorem noncard_same {h g : Hand} {p : Seat} {a : Action}
    (ok : h.step p a = .ok g) (nc : ∀ id down, a ≠ .card id down)
    (nr : ∀ to, a ≠ .raiseTo to) :
    retained h (!h.dealer) = retained g (!g.dealer) := by
  cases implements ok with
  | put c d _ _ _ _ => exact (nc c.id d rfl).elim
  | raise k t _ _ _ _ => exact (nr t.points rfl).elim
  | accept o ph => rfl
  | choose ph => rfl
  | stop w k a why => rfl

noncomputable def response (handler : Handler) (h : Hand) (p : Seat) : Option (Except Error (Static × State)) :=
  open scoped Classical in
  if matchesSource handler then
    some ((interpret handler (fields h) p).map (fun s => (retained h (cached h).first,s)))
  else none

private theorem response_eq (handler : Handler) (h : Hand) (p : Seat) (a : Action) (v : Valid h)
    (witness : matchesSource handler)
    (result : interpret handler (fields h) p = (h.step p a).map fields)
    (nc : ∀ id down, a ≠ .card id down) (nr : ∀ to, a ≠ .raiseTo to) :
    response handler h p = some ((h.step p a).map expected) := by
  unfold response
  rw [if_pos witness,result,cache_fields h v]
  cases e : h.step p a with
  | error err => rfl
  | ok g => simp [Except.map,expected,noncard_same e nc nr]

open VerifiedDispatch (Route Payload CompiledArm tagOf payloadOf)

noncomputable def route (h : Hand) (p : Seat) (payload : Payload) : Route → Option (Except Error (Static × State))
  | .play down => match payload with
    | .id id => (VerifiedPlay.parseSource VerifiedDispatch.engineSource).map fun pr =>
      (VerifiedPlay.eval pr h p id down).map (fun m => packed m.hand (playCaches h m))
    | _ => none
  | .raise => match payload with
    | .to n => (checkedOffer h p n).map (Except.map (fun pair => packed pair.1 pair.2))
    | _ => none
  | .acceptRaise => response acceptRaise h p
  | .fold => response foldRaise h p
  | .acceptEleven => response acceptEleven h p
  | .foldEleven => response foldEleven h p
  | .concede => response concede h p

noncomputable def arms (h : Hand) (p : Seat) (a : Action) : List CompiledArm → Option (Except Error (Static × State))
  | [] => none
  | (t,r) :: rest => if t = tagOf a then route h p (payloadOf a) r else arms h p a rest

theorem active (h : Hand) (p : Seat) (a : Action) (v : Valid h) (turn : h.actor = some p) :
    arms h p a VerifiedDispatch.actualCompiled.arms = some ((h.step p a).map expected) := by
  cases a <;> simp only [arms,VerifiedDispatch.actualCompiled,tagOf,payloadOf,route,reduceCtorEq,↓reduceIte]
  case card id down =>
    cases down <;> simp only [arms,VerifiedDispatch.actualCompiled,tagOf,payloadOf,route,reduceCtorEq,↓reduceIte]
    all_goals exact packed_play h p id _ v turn
  case raiseTo n =>
    rw [offer_caches h p n v turn]
    exact congrArg some (good_result h p (.raiseTo n) v)
  case acceptRaise =>
    exact response_eq acceptRaise h p .acceptRaise v accept_raise_source
      (accept_raise h p v turn) (by simp) (by simp)
  case fold =>
    exact response_eq foldRaise h p .fold v fold_raise_source
      (fold_raise h p v turn) (by simp) (by simp)
  case acceptEleven =>
    exact response_eq acceptEleven h p .acceptEleven v accept_eleven_source
      (accept_eleven h p v turn) (by simp) (by simp)
  case foldEleven =>
    exact response_eq foldEleven h p .foldEleven v fold_eleven_source
      (fold_eleven h p v turn) (by simp) (by simp)
  case concede =>
    exact response_eq concede h p .concede v concede_source
      (concede_hand h p v turn) (by simp) (by simp)

noncomputable def dispatch (h : Hand) (p : Seat) (a : Action) : Option (Except Error (Static × State)) := do
  let pr ← VerifiedDispatch.parseProgram VerifiedDispatch.engineSource
  let code ← VerifiedDispatch.compileProgram pr
  match VerifiedDispatch.evalGuard code.guard h p with
  | .error e => some (.error e)
  | .ok _ => arms h p a code.arms

/-- The combined source dispatcher now checks the actual allocated play,
offer and response field projections, including literal next-player writes
and the preserved original leader, on every valid typed hand. -/
theorem full_step (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    dispatch h p a = some ((h.step p a).map expected) := by
  unfold dispatch
  rw [VerifiedDispatch.parsed_engine_source]
  simp only [Bind.bind,Option.bind,VerifiedDispatch.compiled_engine_program]
  cases guard : VerifiedDispatch.evalGuard VerifiedDispatch.actualCompiled.guard h p with
  | ok u =>
    apply active h p a v
    unfold VerifiedDispatch.evalGuard at guard
    split at guard
    · contradiction
    · split at guard
      · rename_i eq
        exact (next_player h).symm.trans eq
      · contradiction
  | error e =>
    rw [← RustDispatch.step_eq h p a v,← VerifiedDispatch.compiled_dispatch_eq]
    simp [VerifiedDispatch.runProgram,guard,Except.bind,Except.map]

def validationSource := include_str (Truco.RustInputs.root / "crates/truco-engine/src/validation.rs")

/-- Both supported source revisions contain this entire method in the
selected interval. Its third match arm diverges, so the typed seat encoding
is important at each mutation site. -/
def mutableHandChecked : Bool :=
  let fragment := String.mk ((validationSource.toList.drop 1900).take 650)
  match VerifiedRules.lex fragment with
  | none => false
  | some ts => VerifiedRules.blockAfter
      ["pub","(","crate",")","fn","player_hand_mut","(","state",":","&","mut","GameState",",",
       "player",":","Player",",",")","-",">","&","mut","smallvec",":",":","SmallVec","<","[","Card",";","3","]",">"] ts ==
      VerifiedRules.lex "match player { 0 => &mut state.hands.zero, 1 => &mut state.hands.one,
        _ => unreachable!(\"player ids are validated to 0|1 before hand access\"), }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem mutable_hand_checked : mutableHandChecked = true := by decide

/-- This readiness proposition explicitly includes the linked helper bodies
that the individual action interpreters call. Their source certificates are
all checked in the kernel before execution is admitted. -/
def helpersReady : Prop :=
  (Rules.compareFaceChecked = true ∧ Rules.comparePlaysChecked = true ∧
    Rules.winnerChecked = true ∧ Rules.expectedLeaderChecked = true ∧ Rules.firstLeaderChecked = true) ∧
  mutableHandChecked = true ∧
  VerifiedMenu.helpersChecked VerifiedDispatch.engineSource VerifiedMenu.stateSource
    VerifiedMenu.rulesSource VerifiedOffer.librarySource = true ∧
  VerifiedDispatch.functionBody responseFragment endHeader = some renderEnd.toList ∧
  VerifiedRulesScore.parsedEleven = some (.either (.eq true 11) (.eq false 11)) ∧
  VerifiedRulesScore.parsedWinner = some
    (.choose (.ge true 12) (some true) (.choose (.ge false 12) (some false) (.done none)))

theorem helpers_ready : helpersReady :=
  ⟨Rules.rules_checked,mutable_hand_checked,VerifiedMenu.helpers_checked,end_source,
    VerifiedRulesScore.eleven_parsed,VerifiedRulesScore.winner_parsed⟩

noncomputable def checkedDispatch (h : Hand) (p : Seat) (a : Action) :
    Option (Except Error (Static × State)) :=
  open scoped Classical in
  if helpersReady then dispatch h p a else none

theorem checked_full_step (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    checkedDispatch h p a = some ((h.step p a).map expected) := by
  rw [checkedDispatch,if_pos helpers_ready,full_step h p a v]

end HandStores

end Truco.MoveAudit
