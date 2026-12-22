import Truco.HelperAudit
import Truco.MoveAudit
import Truco.RustMatchImport

/-! Additional helper correspondence for the reviewed validation input domain. -/
namespace Truco.InputCorrespondence
open Engine RustNormalizeExtracted

def validSeatNumber (p : Nat) : Prop := p = 0 ∨ p = 1

def validOptionalSeat (p : Option Nat) : Prop :=
  ∀ n ∈ p, validSeatNumber n

def validPlayedSeats (ps : List Nat) : Prop :=
  ∀ n ∈ ps, validSeatNumber n

def validRoundSeats (r : RoundPlayers) : Prop :=
  validSeatNumber r.leader ∧ validOptionalSeat r.winner ∧ validPlayedSeats r.plays

def validInputSeats (x : Players) : Prop :=
  validSeatNumber x.dealer ∧ validSeatNumber x.leader ∧
  validOptionalSeat x.next ∧ validOptionalSeat x.last ∧
  validOptionalSeat x.raise ∧ validOptionalSeat x.decision ∧
  validPlayedSeats x.plays ∧ ∀ r ∈ x.rounds, validRoundSeats r

private theorem numeric_seat (p : Nat) :
    isPlayer p = true ↔ validSeatNumber p := by
  simp [isPlayer,validSeatNumber]

private theorem optional_seat (p : Option Nat) :
    p.any (!isPlayer ·) = false ↔ validOptionalSeat p := by
  cases p <;> simp [validOptionalSeat,numeric_seat]

private theorem played_seats (ps : List Nat) :
    ps.any (!isPlayer ·) = false ↔ validPlayedSeats ps := by
  induction ps with
  | nil => simp [validPlayedSeats]
  | cons p ps ih =>
    simp [validPlayedSeats] at *
    simp [numeric_seat,ih]

private theorem round_seats (r : RoundPlayers) :
    badRound r = false ↔ validRoundSeats r := by
  simp [badRound,validRoundSeats,optional_seat,played_seats,numeric_seat,validPlayedSeats,and_assoc]

/-- All raw seat fields are checked, including the absent/optional values
and each player of each completed or current round. This theorem includes
numeric IDs outside the typed hand domain. -/
theorem validate_players_iff (x : Players) :
    validatePlayers x = .ok () ↔ validInputSeats x := by
  have rounds : x.rounds.any badRound = false ↔ ∀ r ∈ x.rounds, validRoundSeats r := by
    induction x.rounds with
    | nil => simp
    | cons r rs ih => simp [round_seats,ih]
  simp [validatePlayers,validInputSeats,numeric_seat,optional_seat,played_seats,rounds,round_seats,validPlayedSeats,and_assoc]

theorem invalid_seats (x : Players) (bad : ¬validInputSeats x) :
    validatePlayers x = .error .invalidState := by
  have neq := mt (validate_players_iff x).mp bad
  unfold validatePlayers at *
  split <;> simp_all

/-- The two independent seat-number interpretations agree before mutation. -/
theorem player_predicate (p : Nat) :
    EngineMir.invoke EngineMir.valid (.num p) = some (EngineMir.flag (isPlayer p)) :=
  EngineMir.valid_eq p

/-- Rust's fallback branch in other_player returns zero for any nonzero
numeric input. On typed seats this dispatch specializes to seat negation. -/
theorem other_numeric (p : Nat) :
    EngineMir.invoke EngineMir.other (.num p) = some (.num (if p = 0 then 1 else 0)) := by
  cases p <;> rfl

/-- The mutable seat selector is a partial operation. The absent result
stands for the unreachable Rust arm. -/
theorem invalid_mutable_seat (h : Hand) (p : Nat) (bad : 2 ≤ p) :
    handAt h p = none := by
  cases p with
  | zero => omega
  | succ p => cases p with
    | zero => omega
    | succ _ => rfl

/-- For the face-up helper alone, the parsed rank and suit tables specialize
directly to Lean's card comparison. -/
theorem compare_face_up (t : Rank) (a b : Card) :
    MoveAudit.Rules.face t a b = some (compareFaces t a b) := by
  rw [MoveAudit.Rules.face_eval,RustEquivalence.compare_face_up]

/-- The first leader is read from the earliest recorded round even on an
inconsistent history. Its equality with the opening seat uses consistency
in the validator and is proved separately. -/
theorem first_leader_field (h : Hand) :
    MoveAudit.Rules.checkedFirstLeader h =
      some ((h.rounds.head?.map Round.leader).getD (!h.dealer)) := by
  simp [MoveAudit.Rules.checkedFirstLeader,MoveAudit.Rules.rules_checked,
    RustExtracted.firstLeader,RustEquivalence.other_player]

/-- The bidding search uses the supplied current leader. The validator
checks this equality before either live or finished bidding search. -/
theorem ordinary_turn_from_field (h : Hand) (leader : Seat)
    (matched : leader = RustExtracted.expectedLeader h.dealer h.rounds) :
    RustBiddingExtracted.ordinaryTurn h =
      (h.lead.map (fun a => RustExtracted.otherPlayer a.player)).getD leader := by
  simp [RustBiddingExtracted.ordinaryTurn,RustTransitionModel.ordinaryLeader,matched]

/-- The unplayed higher-stake branch reads the current leader's seat with
the ladder-index parity specified by Rust. Earlier validator checks justify
using the derived current leader in the extracted bidding helper. -/
theorem accepted_opening_from_field (h : Hand) (leader : Seat)
    (matched : leader = RustExtracted.expectedLeader h.dealer h.rounds)
    (raised : h.stake ≠ .one) (rounds : h.rounds = []) (lead : h.lead = none) :
    RustBiddingExtracted.accepted h true =
      [some (if ((RustExtracted.raiseLadder.idxOf? h.stake.points).getD 0) % 2 = 1
        then leader else RustExtracted.otherPlayer leader)] := by
  cases stake : h.stake <;>
    simp_all [RustBiddingExtracted.accepted,Stake.points,RustTransitionModel.ordinaryLeader]

/-- This combines the typed raise-ladder successor with its exact
numeric fallback. Every possible byte passed to next_raise_after is covered. -/
theorem next_raise_numeric (value : Nat) :
    RustExtracted.nextRaise value =
      if value = 1 then some 3 else if value = 3 then some 6
      else if value = 6 then some 9 else if value = 9 then some 12 else none := by
  by_cases a : value = 1
  · subst value; decide
  by_cases b : value = 3
  · subst value; decide
  by_cases c : value = 6
  · subst value; decide
  by_cases d : value = 9
  · subst value; decide
  simp [a,b,c,d,RustEquivalence.no_next_raise value ⟨a,b,c,d⟩]

end Truco.InputCorrespondence
