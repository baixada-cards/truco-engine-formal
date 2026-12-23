import TrucoRust
import Truco.EngineMir
import Truco.VerifiedDispatchParser
import Truco.RustNormalizeExtracted

/-! Candidate source witness for pre-normalization player validation and
retained-card removal. The proof uses typed cards and raw numeric player ids;
wire decoding and Rust's allocation and borrowing implementations are outside
this model. It checks the candidate only, whose validation guard is absent
from the published pin. -/
namespace Truco.ReviewNormalize
open Engine RustNormalizeExtracted VerifiedDispatch

inductive SeatCheck where
  | dealer | leader | next | last | offer | decision | plays | rounds
  deriving DecidableEq, Repr

def SeatCheck.source : SeatCheck → String
  | .dealer => "!is_player(state.dealer)"
  | .leader => "!is_player(state.current_round.leader)"
  | .next => "state.next_player.is_some_and(|player| !is_player(player))"
  | .last => "state.last_raised_by.is_some_and(|player| !is_player(player))"
  | .offer => "state.pending_raise.as_ref().is_some_and(|raise| !is_player(raise.raised_by))"
  | .decision => "state.pending_decision.as_ref().is_some_and(|decision| !is_player(decision.player))"
  | .plays => "state.current_round.plays.iter().any(|play| !is_player(play.player))"
  | .rounds => "state.completed_rounds.iter().any(|round| { !is_player(round.leader) || round.winner.is_some_and(|winner| !is_player(winner)) || round.plays.iter().any(|play| !is_player(play.player)) })"

structure Syntax where
  firstId : Nat
  secondId : Nat
  checks : List SeatCheck
  startingValue : Nat
  zeroHand : Seat
  oneHand : Seat
  deriving DecidableEq, Repr

def handField (p : Seat) : String := if p then "zero" else "one"

def renderIsPlayer (pr : Syntax) : List String :=
  tokens ("matches!(player, " ++ toString pr.firstId ++ " | " ++ toString pr.secondId ++ ")")

def renderPlayers (pr : Syntax) : List String :=
  tokens ("if " ++ String.intercalate " || " (pr.checks.map SeatCheck.source) ++
    " { return Err(EngineError::InvalidInitialState); } Ok(())")

def renderHand (pr : Syntax) : List String :=
  tokens ("match player { 0 => &mut state.hands." ++ handField pr.zeroHand ++
    ", 1 => &mut state.hands." ++ handField pr.oneHand ++
    ", _ => unreachable!(\"player ids are validated to 0|1 before hand access\"), }")

def renderNormalize (pr : Syntax) : List String := tokens (
  "validate_state_players(&state)?; " ++
  "if state.last_raised_by.is_none() { state.last_raised_by = state.pending_raise.as_ref().map(|pending_raise| pending_raise.raised_by); } " ++
  "if state.hand_value == " ++ toString pr.startingValue ++ " && state.pending_raise.is_none() { state.last_raised_by = None; } " ++
  "let played_cards: Vec<(Player, Card)> = state.current_round.plays.iter().map(|play| (play.player, play.card.clone())).collect(); " ++
  "for (player, played_card) in played_cards { let hand = player_hand_mut(&mut state, player); " ++
  "if let Some(index) = hand.iter().position(|card| card.id == played_card.id) { if hand[index] != played_card { " ++
  "return Err(EngineError::InvalidInitialState); } hand.remove(index); } } Ok(state)")

def playerHeader := "\nfn is_player(player: Player) -> bool {\n"
def playersHeader := "\nfn validate_state_players(state: &GameState) -> Result<(), EngineError> {\n"
def handHeader := "\npub(crate) fn player_hand_mut(\n    state: &mut GameState,\n    player: Player,\n) -> &mut smallvec::SmallVec<[Card; 3]> {\n"
def normalizeHeader := "\npub(crate) fn normalize_state(mut state: GameState) -> Result<GameState, EngineError> {\n"

/-- A top-level method uses an unindented closing brace. Uniqueness of the
complete source signature and exact body token equality are both checked. -/
def body (src header : String) : Option (List Char) := do
  let rest ← seekChars header.toList src.toList
  if (seekChars header.toList rest).isSome then none else untilChars "\n}".toList rest []

def methodMatches (src header : String) (rendered : List String) : Bool :=
  match body src header with
  | none => false
  | some cs => lexAux cs [] == rendered

private theorem option_checked {α β : Type} (x : Option α) (f : α → Option β) {b : β}
    (eq : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp_all

theorem method_matches_sound {src header : String} {rendered : List String}
    (ok : methodMatches src header rendered = true) :
    ∃ cs, body src header = some cs ∧ lexAux cs [] = rendered ∧
      ∃ before after, src.toList = before ++ header.toList ++ cs ++ "\n}".toList ++ after := by
  unfold methodMatches at ok
  cases eq : body src header <;> simp [eq] at ok
  rename_i cs
  refine ⟨cs,rfl,ok,?_⟩
  unfold body at eq
  obtain ⟨rest,tail,eq⟩ := option_checked _ _ eq
  by_cases dupe : (seekChars header.toList rest).isSome = true
  · rw [if_pos dupe] at eq
    contradiction
  · rw [if_neg dupe] at eq
    obtain ⟨before,h⟩ := seekChars_sound tail
    obtain ⟨after,k⟩ := untilChars_sound (accumulator := []) eq
    simp only [List.reverse_nil,List.nil_append] at k
    exact ⟨before,after,by rw [h,k]; simp [List.append_assoc]⟩

def sourceMatches (src : String) (pr : Syntax) : Bool :=
  methodMatches src playerHeader (renderIsPlayer pr) &&
  methodMatches src playersHeader (renderPlayers pr) &&
  methodMatches src handHeader (renderHand pr) &&
  methodMatches src normalizeHeader (renderNormalize pr)

def actual : Syntax := ⟨0,1,[.dealer,.leader,.next,.last,.offer,.decision,.plays,.rounds],1,true,false⟩
def candidateSource := include_str (Truco.RustInputs.root / "crates/truco-engine/src/validation.rs")

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked_source : sourceMatches candidateSource actual = true := by decide

/-- Each predicate reads raw numeric source fields, including nested round
winners and played-card player ids, before any field is overwritten. -/
def validId (pr : Syntax) (n : Nat) : Bool := n == pr.firstId || n == pr.secondId

def badRoundId (pr : Syntax) (r : RoundPlayers) : Bool :=
  !validId pr r.leader || r.winner.any (!validId pr ·) || r.plays.any (!validId pr ·)

def badField (pr : Syntax) (x : Players) : SeatCheck → Bool
  | .dealer => !validId pr x.dealer
  | .leader => !validId pr x.leader
  | .next => x.next.any (!validId pr ·)
  | .last => x.last.any (!validId pr ·)
  | .offer => x.raise.any (!validId pr ·)
  | .decision => x.decision.any (!validId pr ·)
  | .plays => x.plays.any (!validId pr ·)
  | .rounds => x.rounds.any (badRoundId pr)

def evalPlayers (pr : Syntax) (x : Players) : Except Error Unit :=
  if pr.checks.any (badField pr x) then .error .invalidState else .ok ()

theorem player_model (x : Players) : evalPlayers actual x = validatePlayers x := by
  simp [evalPlayers,validatePlayers,actual,badField,validId,isPlayer,badRoundId,badRound,Bool.or_assoc]

/-- Universal raw-identifier validation: all ids recognized by this eight-field
source layout must equal either zero or one. -/
theorem valid_identifier (n : Nat) : validId actual n = true ↔ n = 0 ∨ n = 1 := by
  simp [validId,actual]

/-- Every invalid field is rejected before the normalizer can clear the last
raiser or attempt mutable hand access. -/
theorem reject_bad_field (x : Players) (f : SeatCheck) (bad : badField actual x f = true) :
    evalPlayers actual x = .error .invalidState := by
  have membership : f ∈ actual.checks := by cases f <;> decide
  have any : actual.checks.any (badField actual x) = true := List.any_eq_true.mpr ⟨f,membership,bad⟩
  simp [evalPlayers,any]

theorem reject_invalid_last (x : Players) (p : Nat) (last : x.last = some p)
    (bad : p ≠ 0 ∧ p ≠ 1) : evalPlayers actual x = .error .invalidState := by
  apply reject_bad_field x .last
  simp [badField,last,validId,actual,bad.1,bad.2]

/-- Explicit source mutation expressions. The source's two statements first
infer the missing last raiser and then clear it only for a one-point hand
without an offer. -/
def evalLast (pr : Syntax) (h : Hand) : Option Seat :=
  let pending := match h.phase with | .pending o => some o.bySeat | _ => none
  let inferred := if h.last.isNone then pending else h.last
  if h.stake.points == pr.startingValue && pending.isNone then none else inferred

def handSeat (pr : Syntax) (p : Nat) : Option Seat :=
  match p with | 0 => some pr.zeroHand | 1 => some pr.oneHand | _ => none

/-- Source operations run in their checked order. A typed current round
contains zero or one played card; malformed longer lists are beyond this
hand representation and checked separately on import. `none` represents the
source's unreachable hand accessor panic. -/
def eval (pr : Syntax) (x : Players) (h : Hand) : Option (Except Error Hand) :=
  match evalPlayers pr x with
  | .error e => some (.error e)
  | .ok _ =>
    let last := evalLast pr h
    match h.lead with
    | none => some (.ok {h with last})
    | some a => match handSeat pr (seatNumber a.player) with
      | none => none
      | some p => some ((RustExtracted.positionRemove a.card (h.hands p)).map
          (fun remaining => {h with last,hands := replace h.hands p remaining}))

theorem invalid_raw_precedes_mutation (x : Players) (h : Hand) (f : SeatCheck)
    (bad : badField actual x f = true) : eval actual x h = some (.error .invalidState) := by
  simp [eval,reject_bad_field x f bad]

private theorem last_model (h : Hand) : evalLast actual h = RustExtracted.normalizeLast h := by
  cases ph : h.phase <;> cases k : h.stake <;>
    simp [evalLast,actual,RustExtracted.normalizeLast,ph,k,Stake.points]

private theorem hand_model (p : Seat) : handSeat actual (seatNumber p) = some p := by cases p <;> rfl

/-- Independent source interpretation of normalization, compared directly to
RustNormalize's recursive retained-card implementation, without assuming the
Python-generated normalizer body. No panic is possible on a typed hand. -/
theorem eval_model (e : Export) :
    eval actual (players e) e.hand = some (RustExtracted.normalizeTyped e.hand) := by
  simp [eval,player_model,typed_players,last_model,RustExtracted.normalizeTyped,Bind.bind,Except.bind]
  cases lead : e.hand.lead with
  | none => rfl
  | some a =>
    simp only [hand_model,← RustEquivalence.retainCheck_position]
    cases RustExtracted.retainCheck a.card (e.hand.hands a.player) <;> rfl

/-- Checking the candidate Rust source is sufficient for all typed imports
and the supplied raw-id rejection results. -/
def checkedEval (src : String) (x : Players) (h : Hand) : Option (Except Error Hand) :=
  if sourceMatches src actual then eval actual x h else none

theorem source_normalize (e : Export) :
    checkedEval candidateSource (players e) e.hand = some (RustExtracted.normalizeTyped e.hand) := by
  simp [checkedEval,checked_source,eval_model]

theorem source_invalid_raw (x : Players) (h : Hand) (f : SeatCheck)
    (bad : badField actual x f = true) :
    checkedEval candidateSource x h = some (.error .invalidState) := by
  simp [checkedEval,checked_source,invalid_raw_precedes_mutation x h f bad]

/-- The predicate used by every raw seat check agrees with the compiler's
switchInt, including values normalized away by the old importer. -/
theorem valid_id_mir (n : Nat) :
    EngineMir.invoke EngineMir.valid (.num n) = some (EngineMir.flag (validId actual n)) := by
  rw [EngineMir.valid_eq]
  rfl

end Truco.ReviewNormalize

#print axioms Truco.ReviewNormalize.checked_source
#print axioms Truco.ReviewNormalize.source_invalid_raw
#print axioms Truco.ReviewNormalize.source_normalize
#print axioms Truco.ReviewNormalize.valid_id_mir
