import TrucoRust
import Truco.RustBiddingExtracted
import Truco.RustAtomic
import Truco.RustLifecycle
import Truco.RustHandImport
import Truco.VerifiedRules
import Truco.EngineMir
import Truco.Wire

/-! Public value helpers and partial operations used by the typed engine.
A failed mutable selector represents a Rust unreachable! branch. -/
namespace Truco.HelperAudit
open Engine RustAtomic

theorem seat_encoding (p : Seat) :
    rawSeat p = EngineMir.seat p ∧ RustLifecycle.inputSeat (rawSeat p) = some p ∧
    Wire.player p = Lean.toJson (rawSeat p) := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

def readHand (cs : Hands) : Nat → List Held
  | 0 => cs true
  | 1 => cs false
  | _ => []

def writeHand (cs : Hands) (cards : List Held) : Nat → Option Hands
  | 0 => some (replace cs true cards)
  | 1 => some (replace cs false cards)
  | _ => none

theorem select_hand (cs : Hands) (p : Seat) (cards : List Held) :
    readHand cs (rawSeat p) = cs p ∧
    writeHand cs cards (rawSeat p) = some (replace cs p cards) := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem invalid_read (cs : Hands) (id : Nat) (bad : 1 < id) : readHand cs id = [] := by
  match id with
  | 0 | 1 => omega
  | _+2 => rfl

def award (s : Scores) (points : Nat) : Nat → Option Scores
  | 0 => some (replace s true (min (min 255 (s true + points)) 12))
  | 1 => some (replace s false (min (min 255 (s false + points)) 12))
  | _ => none

theorem score (s : Scores) (p : Seat) (points : Nat) :
    award s points (rawSeat p) = some (RustExtracted.awardScore s p points) ∧
    award s points (rawSeat p) = some (replace s p (min 12 (s p + points))) := by
  have h : award s points (rawSeat p) = some (RustExtracted.awardScore s p points) := by
    cases p <;> rfl
  exact ⟨h, by rw [h,RustEquivalence.score_award]⟩

/-- The ordinary addition inside the validator is bounded even before min. -/
theorem historical_add (prior : Nat) (w : prior < 12) (k : Stake) :
    prior + k.points ≤ 255 ∧ (UInt8.ofNat prior + UInt8.ofNat k.points).toNat =
      prior + k.points := by
  have hk : k.points ≤ 12 := by cases k <;> decide
  rw [UInt8.toNat_add]
  change prior + k.points ≤ 255 ∧ (prior % 256 + k.points % 256) % 256 = prior + k.points
  constructor <;> omega

/-- The Rust lookup used by accepted_raisers cannot reach expect's panic. -/
theorem ladder_index (k : Stake) :
    (RustExtracted.raiseLadder.idxOf? k.points).isSome = true := by
  cases k <;> decide

theorem pending_award (k : Stake) (last : Option Seat) (actor : Seat)
    (offer : Nat × Nat × Seat)
    (mem : offer ∈ RustBiddingExtracted.pendingOffers k.points last actor) :
    ∃ step : Stake, offer.1 = step.points := by
  have good : (RustBiddingExtracted.pendingOffers k.points last actor).all
      (fun o => RustExtracted.raiseLadder.contains o.1) = true := by
    cases k <;> cases actor <;> cases last with
    | none => decide
    | some p => cases p <;> decide
  have m := List.all_eq_true.mp good offer mem
  simp [RustExtracted.raiseLadder] at m
  rcases m with h | h | h | h | h
  · exact ⟨.one,h⟩
  · exact ⟨.three,h⟩
  · exact ⟨.six,h⟩
  · exact ⟨.nine,h⟩
  · exact ⟨.twelve,h⟩

theorem pending_add (k : Stake) (last : Option Seat) (actor : Seat)
    (offer : Nat × Nat × Seat)
    (mem : offer ∈ RustBiddingExtracted.pendingOffers k.points last actor)
    (prior : Nat) (w : prior < 12) :
    (UInt8.ofNat prior + UInt8.ofNat offer.1).toNat = prior + offer.1 := by
  obtain ⟨step,eq⟩ := pending_award k last actor offer mem
  rw [eq]
  exact (historical_add prior w step).2

theorem manilha (t : Rank) (c : Card) :
    RustExtracted.isManilha t c = decide (c.rank = wild t) := by
  have eq : RustExtracted.nextRank t = wild t := by
    apply Fin.ext
    exact Option.some.inj ((VerifiedRules.source_next t).symm.trans (VerifiedRules.manilha_rule t))
  simp [RustExtracted.isManilha,eq]

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def errorSource := include_str (Truco.RustInputs.root / "crates/truco-engine/src/error.rs")

theorem card_source : String.mk (VerifiedRules.cardsSource.toList.drop 2433) =
    r#"impl Card {
    pub fn is_manilha(&self, turnup: &Turnup) -> bool {
        self.rank == turnup.rank.next_for_manilha()
    }
}
"# := by rfl

theorem state_source : String.mk (VerifiedMenu.stateSource.toList.drop 2291) =
    r#"impl Hands {
    pub fn player(&self, player: Player) -> &[Card] {
        match player {
            0 => &self.zero,
            1 => &self.one,
            _ => &[],
        }
    }
}

impl Score {
    /// Award points to a player, saturating at [`crate::MATCH_TARGET`].
    ///
    /// Panics if `player` is not `0` or `1`; engine call sites only pass
    /// players that already went through turn validation.
    pub fn award(&mut self, player: Player, points: u8) {
        let entry = match player {
            0 => &mut self.zero,
            1 => &mut self.one,
            _ => unreachable!("player ids are validated to 0|1 before scoring"),
        };
        *entry = entry.saturating_add(points).min(crate::MATCH_TARGET);
    }
}
"# := by rfl

theorem code_source : String.mk (errorSource.toList.drop 1151) =
    r#"impl EngineError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::InvalidInitialState => "INVALID_INITIAL_STATE",
            Self::HandAlreadyDecided => "HAND_ALREADY_DECIDED",
            Self::NoActiveHand => "NO_ACTIVE_HAND",
            Self::HandStillInProgress => "HAND_STILL_IN_PROGRESS",
            Self::MatchAlreadyDecided => "MATCH_ALREADY_DECIDED",
            Self::ActOutOfTurn => "ACT_OUT_OF_TURN",
            Self::CardNotInHand => "CARD_NOT_IN_HAND",
            Self::HideNotAllowedInFirstRound => "HIDE_NOT_ALLOWED_IN_FIRST_ROUND",
            Self::RaiseNotAllowed => "RAISE_NOT_ALLOWED",
            Self::InvalidRaiseTarget => "INVALID_RAISE_TARGET",
            Self::NoPendingRaise => "NO_PENDING_RAISE",
            Self::NoPendingElevenDecision => "NO_PENDING_ELEVEN_DECISION",
            Self::RaisePending => "RAISE_PENDING",
            Self::DecisionPending => "DECISION_PENDING",
            Self::InvalidPlayer => "INVALID_PLAYER",
            Self::SerializationFailed => "SERIALIZATION_FAILED",
        }
    }
}
"# := by rfl

def mutableSelector := r#"pub(crate) fn player_hand_mut(
    state: &mut GameState,
    player: Player,
) -> &mut smallvec::SmallVec<[Card; 3]> {
    match player {
        0 => &mut state.hands.zero,
        1 => &mut state.hands.one,
        _ => unreachable!("player ids are validated to 0|1 before hand access"),
    }
}"#

theorem mutable_source :
    (RustHandImport.validationSource.toList.drop 2219).take mutableSelector.length = mutableSelector.toList ∨
    (RustHandImport.validationSource.toList.drop 1976).take mutableSelector.length = mutableSelector.toList := by decide

def rustCode : Error → String
  | .invalidState => "INVALID_INITIAL_STATE"
  | .handOver => "HAND_ALREADY_DECIDED"
  | .noHand => "NO_ACTIVE_HAND"
  | .inProgress => "HAND_STILL_IN_PROGRESS"
  | .matchOver => "MATCH_ALREADY_DECIDED"
  | .outOfTurn => "ACT_OUT_OF_TURN"
  | .missingCard => "CARD_NOT_IN_HAND"
  | .hideFirst => "HIDE_NOT_ALLOWED_IN_FIRST_ROUND"
  | .cannotRaise => "RAISE_NOT_ALLOWED"
  | .wrongTarget => "INVALID_RAISE_TARGET"
  | .noRaise => "NO_PENDING_RAISE"
  | .noDecision => "NO_PENDING_ELEVEN_DECISION"
  | .raisePending => "RAISE_PENDING"
  | .decisionPending => "DECISION_PENDING"
  | .invalidPlayer => "INVALID_PLAYER"

theorem code_eq (e : Error) : rustCode e = Wire.code e := by cases e <;> rfl

end Truco.HelperAudit
