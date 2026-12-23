import TrucoRust
import Truco.VerifiedSchema

/-! A syntax witness is accepted only when reprinting the declarations, with
the surrounding source, reconstructs each entire Rust module in the kernel. -/
namespace Truco.VerifiedSchema
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def stateSource := include_str (Truco.RustInputs.root / "crates/truco-engine/src/state.rs")

theorem state_source : stateSource =
  "use serde::{Deserialize, Serialize};\nuse smallvec::SmallVec;\n\nuse crate::cards::{Card, Turnup};\n\npub type Player = u8;\n\n" ++
  render .score ++
  "\n" ++
  render .completedRound ++
  "\n" ++
  render .playedCard ++
  "\n#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]\n#[serde(rename_all = \"snake_case\")]\npub enum Visibility {\n    Up,\n    Down,\n}\n\n" ++
  render .currentRound ++
  "\n" ++
  render .pendingRaise ++
  "\n#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]\npub enum PendingDecisionKind {\n    #[serde(rename = \"mao_de_onze\")]\n    MaoDeOnze,\n}\n\n" ++
  render .pendingDecision ++
  "\n" ++
  render .gameState ++
  "\n" ++
  render .hands ++
  "\nimpl Hands {\n    pub fn player(&self, player: Player) -> &[Card] {\n        match player {\n            0 => &self.zero,\n            1 => &self.one,\n            _ => &[],\n        }\n    }\n}\n\nimpl Score {\n    /// Award points to a player, saturating at [`crate::MATCH_TARGET`].\n    ///\n    /// Panics if `player` is not `0` or `1`; engine call sites only pass\n    /// players that already went through turn validation.\n    pub fn award(&mut self, player: Player, points: u8) {\n        let entry = match player {\n            0 => &mut self.zero,\n            1 => &mut self.one,\n            _ => unreachable!(\"player ids are validated to 0|1 before scoring\"),\n        };\n        *entry = entry.saturating_add(points).min(crate::MATCH_TARGET);\n    }\n}\n" := by rfl

def match_typesSource := include_str (Truco.RustInputs.root / "crates/truco-engine/src/match_types.rs")

theorem match_types_source : match_typesSource =
  "use serde::{Deserialize, Serialize};\n\nuse crate::{Card, GameState, Player, PublicState, Score};\n\n" ++
  render .engineState ++
  "\n" ++
  render .matchState ++
  "\n#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]\npub struct MatchSnapshot {\n    pub score: Score,\n    pub winner: Option<Player>,\n    pub next_dealer: Player,\n    pub current_player: Option<Player>,\n    pub hand_in_progress: bool,\n    pub hand: Option<PublicState>,\n}\n\n#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]\npub struct PlayerHandView {\n    pub public_state: PublicState,\n    pub hand: Vec<Card>,\n}\n\n#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]\npub struct PlayerMatchView {\n    pub player: Player,\n    pub score: Score,\n    pub winner: Option<Player>,\n    pub next_dealer: Player,\n    pub current_player: Option<Player>,\n    pub hand_in_progress: bool,\n    pub hand: Option<PlayerHandView>,\n}\n" := by rfl

def cardsSource := include_str (Truco.RustInputs.root / "crates/truco-engine/src/cards.rs")

theorem cards_source : cardsSource =
  "use serde::{Deserialize, Serialize};\nuse std::sync::Arc;\n\n/// Rank ordering follows the agreed non-manilha fixture order.\n#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]\npub enum Rank {\n    #[serde(rename = \"4\")]\n    Four,\n    #[serde(rename = \"5\")]\n    Five,\n    #[serde(rename = \"6\")]\n    Six,\n    #[serde(rename = \"7\")]\n    Seven,\n    #[serde(rename = \"Q\")]\n    Queen,\n    #[serde(rename = \"J\")]\n    Jack,\n    #[serde(rename = \"K\")]\n    King,\n    #[serde(rename = \"A\")]\n    Ace,\n    #[serde(rename = \"2\")]\n    Two,\n    #[serde(rename = \"3\")]\n    Three,\n}\n\nimpl Rank {\n    pub fn index(self) -> usize {\n        match self {\n            Self::Four => 0,\n            Self::Five => 1,\n            Self::Six => 2,\n            Self::Seven => 3,\n            Self::Queen => 4,\n            Self::Jack => 5,\n            Self::King => 6,\n            Self::Ace => 7,\n            Self::Two => 8,\n            Self::Three => 9,\n        }\n    }\n\n    pub fn next_for_manilha(self) -> Self {\n        match self {\n            Self::Four => Self::Five,\n            Self::Five => Self::Six,\n            Self::Six => Self::Seven,\n            Self::Seven => Self::Queen,\n            Self::Queen => Self::Jack,\n            Self::Jack => Self::King,\n            Self::King => Self::Ace,\n            Self::Ace => Self::Two,\n            Self::Two => Self::Three,\n            Self::Three => Self::Four,\n        }\n    }\n}\n\n#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]\npub enum Suit {\n    #[serde(rename = \"DIAMONDS\")]\n    Diamonds,\n    #[serde(rename = \"SPADES\")]\n    Spades,\n    #[serde(rename = \"HEARTS\")]\n    Hearts,\n    #[serde(rename = \"CLUBS\")]\n    Clubs,\n}\n\nimpl Suit {\n    pub fn manilha_strength(self) -> usize {\n        match self {\n            Self::Diamonds => 0,\n            Self::Spades => 1,\n            Self::Hearts => 2,\n            Self::Clubs => 3,\n        }\n    }\n}\n\n" ++
  render .turnup ++
  "\n" ++
  render .card ++
  "\nimpl Card {\n    pub fn is_manilha(&self, turnup: &Turnup) -> bool {\n        self.rank == turnup.rank.next_for_manilha()\n    }\n}\n" := by rfl

end Truco.VerifiedSchema
