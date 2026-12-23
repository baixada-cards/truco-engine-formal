import TrucoRust
import Truco.VerifiedResponse

/-! Exact render witnesses for the supported response syntax. The shared
kernel-computed method locator returns a contiguous body from the actual
engine.rs source at its full signature and closing indentation. -/
namespace Truco.VerifiedResponse

private def takeRaiseText (e : Missing) : String :=
  "        let pending_raise = self\n            .state\n            .pending_raise\n            .take()\n            .ok_or(EngineError::" ++ e.name ++ ")?;\n"

private def takeDecisionText (e : Missing) (bound : Bool) : String :=
  (if bound then "        let decision = self\n" else "        self.state\n") ++
  (if bound then "            .state\n" else "") ++
  "            .pending_decision\n            .take()\n            .ok_or(EngineError::" ++ e.name ++ ")?;\n"

private def nextText : Next → String
  | .normal => "        self.state.next_player = if self.state.current_round.plays.is_empty() {\n            Some(self.state.current_round.leader)\n        } else {\n            Some(other_player(self.state.current_round.plays[0].player))\n        };\n"
  | .leader => "        self.state.next_player = Some(self.state.current_round.leader);\n"

def header : Handler → String
  | .acceptRaise .. => "\n    fn apply_accept_raise(&mut self) -> Result<(), EngineError> {\n"
  | .foldRaise .. => "\n    fn apply_fold(&mut self) -> Result<(), EngineError> {\n"
  | .acceptEleven .. => "\n    fn apply_accept_eleven(&mut self) -> Result<(), EngineError> {\n"
  | .foldEleven .. => "\n    fn apply_fold_eleven(&mut self) -> Result<(), EngineError> {\n"
  | .concede .. => "\n    fn apply_concede_hand(&mut self, player: Player) -> Result<(), EngineError> {\n"

def renderBody : Handler → String
  | .acceptRaise e v n => takeRaiseText e ++
    "        self.state.hand_value = pending_raise." ++ v.field ++ ";\n" ++ nextText n ++ "        Ok(())"
  | .foldRaise e v => takeRaiseText e ++
    "        self.end_hand(pending_raise.raised_by, pending_raise." ++ v.field ++ ");\n        Ok(())"
  | .acceptEleven e v n => takeDecisionText e false ++
    "        self.state.hand_value = " ++ v.name ++ ";\n" ++ nextText n ++ "        Ok(())"
  | .foldEleven e v => takeDecisionText e true ++
    "        self.end_hand(other_player(decision.player), " ++ v.name ++ ");\n        Ok(())"
  | .concede v => "        // A pending re-raise implicitly accepted `previous_value`, so a\n        // concession pays the same as a fold there — never less.\n        let awarded = self\n            .state\n            .pending_raise\n            .as_ref()\n            .map(|pending_raise| pending_raise." ++ v.field ++ ")\n            .unwrap_or(self.state.hand_value);\n        self.end_hand(other_player(player), awarded);\n        Ok(())"

def endHeader : String := "\n    fn end_hand(&mut self, winner: Player, awarded_value: u8) {\n"

def renderEndStmt : EndStmt → String
  | .winner => "        self.hand_winner = Some(winner);\n"
  | .clearRaise => "        self.state.pending_raise = None;\n"
  | .clearDecision => "        self.state.pending_decision = None;\n"
  | .clearNext => "        self.state.next_player = None;\n\n"
  | .award => "        self.state.score.award(winner, awarded_value);\n"
  | .matchWinner => "        self.match_winner = score_winner(&self.state.score);"

def renderEnd : String := String.join (endStatements.map renderEndStmt)

def acceptRaise : Handler := .acceptRaise .raise .target .normal
def foldRaise : Handler := .foldRaise .raise .previous
def acceptEleven : Handler := .acceptEleven .eleven .auto .leader
def foldEleven : Handler := .foldEleven .eleven .fold
def concede : Handler := .concede .previous

/-- The same character interval covers the reviewed response suffix in both
source pins. The exact signatures and full bodies are matched in this slice. -/
def responseFragment : String := String.mk ((VerifiedDispatch.engineSource.toList.drop 13570).take 3300)

def matchesSource (handler : Handler) : Prop :=
  VerifiedDispatch.functionBody responseFragment (header handler) = some (renderBody handler).toList

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem accept_raise_source : matchesSource acceptRaise := by unfold matchesSource; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem fold_raise_source : matchesSource foldRaise := by unfold matchesSource; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem accept_eleven_source : matchesSource acceptEleven := by unfold matchesSource; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem fold_eleven_source : matchesSource foldEleven := by unfold matchesSource; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem concede_source : matchesSource concede := by unfold matchesSource; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem end_source : VerifiedDispatch.functionBody responseFragment endHeader = some renderEnd.toList := by decide

/-- The symbolic eleven constants used by the rendered response operands are
also checked against the actual rules file, and its initial-value alias. -/
def rulesSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/rules.rs")
def libSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/lib.rs")

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem auto_constant : (VerifiedDispatch.seekChars
    ("pub(crate) const ELEVEN_AUTO_HAND_VALUE: u8 = 3;".toList) rulesSource.toList).isSome = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem fold_constant : (VerifiedDispatch.seekChars
    ("pub(crate) const ELEVEN_FOLD_AWARD: u8 = INITIAL_HAND_VALUE;".toList) rulesSource.toList).isSome = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initial_constant : (VerifiedDispatch.seekChars
    ("pub const INITIAL_HAND_VALUE: u8 = 1;".toList) libSource.toList).isSome = true := by decide

private theorem slice_contiguous (source : String) (start count : Nat) :
    ∃ before after, source.toList = before ++ (String.mk ((source.toList.drop start).take count)).toList ++ after := by
  refine ⟨source.toList.take start, (source.toList.drop start).drop count, ?_⟩
  change source.toList = source.toList.take start ++ (source.toList.drop start).take count ++ (source.toList.drop start).drop count
  rw [List.append_assoc,List.take_append_drop,List.take_append_drop]

/-- Every checked handler witness denotes a contiguous block in the full
embedded source, including its signature and closing delimiter. -/
theorem method_contiguous (handler : Handler) (witness : matchesSource handler) :
    ∃ before after, VerifiedDispatch.engineSource.toList =
      before ++ (header handler).toList ++ (renderBody handler).toList ++ "\n    }".toList ++ after := by
  obtain ⟨pre,post,sourceEq⟩ := slice_contiguous VerifiedDispatch.engineSource 13570 3300
  obtain ⟨innerPre,innerPost,methodEq⟩ := VerifiedDispatch.functionBody_sound witness
  refine ⟨pre ++ innerPre,innerPost ++ post,?_⟩
  change VerifiedDispatch.engineSource.toList = pre ++ responseFragment.toList ++ post at sourceEq
  rw [sourceEq,methodEq]
  simp only [List.append_assoc]

/-- The verified end_hand render also occurs contiguously in the full source. -/
theorem end_contiguous : ∃ before after, VerifiedDispatch.engineSource.toList =
    before ++ endHeader.toList ++ renderEnd.toList ++ "\n    }".toList ++ after := by
  obtain ⟨pre,post,sourceEq⟩ := slice_contiguous VerifiedDispatch.engineSource 13570 3300
  obtain ⟨innerPre,innerPost,methodEq⟩ := VerifiedDispatch.functionBody_sound end_source
  refine ⟨pre ++ innerPre,innerPost ++ post,?_⟩
  change VerifiedDispatch.engineSource.toList = pre ++ responseFragment.toList ++ post at sourceEq
  rw [sourceEq,methodEq]
  simp only [List.append_assoc]

end Truco.VerifiedResponse
