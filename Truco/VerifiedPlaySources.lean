import Truco.VerifiedDispatchParser

/-! Exact source layout witnesses for three later engine methods. The kernel
checks the full rendered header, body, and closing delimiter at each
character offset in the actual included file. No native source parser is
used, and offsets alone cannot admit different text. -/
namespace Truco.VerifiedPlay

structure MethodWitness where
  offset : Nat
  header : String
  body : String

def MethodWitness.render (w : MethodWitness) : String := w.header ++ w.body ++ "\n    }"

def MethodWitness.matches (w : MethodWitness) (source : String) : Prop :=
  ((source.toList.drop (w.offset / 2)).drop (w.offset - w.offset / 2)).take w.render.toList.length = w.render.toList

/-- Splitting the drop keeps kernel evaluation within its default stack
budget; it denotes the same exact substring at the declared offset. -/
theorem MethodWitness.matches_iff (w : MethodWitness) (source : String) :
    w.matches source ↔
      (source.toList.drop w.offset).take w.render.toList.length = w.render.toList := by
  unfold MethodWitness.matches
  rw [List.drop_drop]
  have bound : w.offset / 2 ≤ w.offset := Nat.div_le_self _ _
  rw [Nat.add_sub_of_le bound]

instance (w : MethodWitness) (source : String) : Decidable (w.matches source) := by
  unfold MethodWitness.matches
  infer_instance

structure SourceLayout where
  hidden : MethodWitness
  play : MethodWitness
  resolve : MethodWitness

def SourceLayout.matches (s : SourceLayout) (source : String) : Prop :=
  s.hidden.matches source ∧ s.play.matches source ∧ s.resolve.matches source

instance (w : SourceLayout) (source : String) : Decidable (w.matches source) := by
  unfold SourceLayout.matches
  infer_instance

def actualSource : SourceLayout := {
  hidden := ⟨10319,"\n    fn hidden_play_allowed(&self) -> bool {\n","        !self.state.completed_rounds.is_empty()"⟩
  play := ⟨11123,"\n    fn apply_play(\n        &mut self,\n        player: Player,\n        card_id: &str,\n        visibility: Visibility,\n    ) -> Result<(), EngineError> {\n","        if self.state.pending_decision.is_some() {\n            return Err(EngineError::DecisionPending);\n        }\n        if self.state.pending_raise.is_some() {\n            return Err(EngineError::RaisePending);\n        }\n        if matches!(visibility, Visibility::Down) && !self.hidden_play_allowed() {\n            return Err(EngineError::HideNotAllowedInFirstRound);\n        }\n\n        let hand = player_hand_mut(&mut self.state, player);\n        let index = hand\n            .iter()\n            .position(|card| card.id.as_ref() == card_id)\n            .ok_or(EngineError::CardNotInHand)?;\n        let card = hand.remove(index);\n        self.state.current_round.plays.push(PlayedCard {\n            player,\n            visibility,\n            card,\n        });\n\n        if self.state.current_round.plays.len() == 1 {\n            self.state.next_player = Some(other_player(player));\n            return Ok(());\n        }\n\n        self.resolve_round();\n        Ok(())"⟩
  resolve := ⟨15576,"\n    fn resolve_round(&mut self) {\n","        let plays = &self.state.current_round.plays;\n        let winner = compare_plays(&self.state.turnup, &plays[0], &plays[1]);\n        let leader = self.state.current_round.leader;\n        self.state.completed_rounds.push(CompletedRound {\n            leader,\n            winner,\n            plays: plays.clone(),\n        });\n        self.state.current_round.plays.clear();\n        self.state.current_round.leader = winner.unwrap_or(leader);\n\n        if let Some(hand_winner) =\n            decide_hand_winner(&self.state.completed_rounds, self.first_round_leader)\n        {\n            self.end_hand(hand_winner, self.state.hand_value);\n            return;\n        }\n\n        self.state.next_player = Some(self.state.current_round.leader);"⟩
}

/-- The historical baseline has different preceding import/constructor text, but
the three method witnesses are byte-for-byte identical. -/
def baselineSource : SourceLayout := {
  hidden := { actualSource.hidden with offset := 10104 }
  play := { actualSource.play with offset := 10908 }
  resolve := { actualSource.resolve with offset := 15361 }
}

def supportedSource (source : String) : Prop :=
  actualSource.matches source ∨ baselineSource.matches source

instance (source : String) : Decidable (supportedSource source) := by
  unfold supportedSource
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem engine_source : supportedSource VerifiedDispatch.engineSource := by decide

end Truco.VerifiedPlay
