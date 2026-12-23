import TrucoRust
import Truco.VerifiedOffer

/-! Kernel parser and vector semantics for the restricted `legal_actions`
method. All branch structure is checked token for token. Action variants and
vector order are parsed from the original Rust source; this does not check the
surrounding Rust compilation or the representation of vector allocation. -/
namespace Truco.VerifiedMenu
open Engine RustTransitionModel VerifiedDispatch

inductive UnitAction where
  | acceptEleven | foldEleven | acceptRaise | fold | concede
  deriving DecidableEq, Repr

def UnitAction.name : UnitAction → String
  | .acceptEleven => "AcceptEleven" | .foldEleven => "FoldEleven"
  | .acceptRaise => "AcceptRaise" | .fold => "Fold" | .concede => "ConcedeHand"

def UnitAction.action : UnitAction → Action
  | .acceptEleven => .acceptEleven | .foldEleven => .foldEleven
  | .acceptRaise => .acceptRaise | .fold => .fold | .concede => .concede

def readUnit : String → Option UnitAction
  | "AcceptEleven" => some .acceptEleven | "FoldEleven" => some .foldEleven
  | "AcceptRaise" => some .acceptRaise | "Fold" => some .fold
  | "ConcedeHand" => some .concede | _ => none

def readDown : String → Option Bool
  | "PlayFaceUp" => some false | "PlayFaceDown" => some true | _ => none

def cardName (down : Bool) : String := if down then "PlayFaceDown" else "PlayFaceUp"

structure MenuSyntax where
  decision : List UnitAction
  pending : List UnitAction
  firstDown : Bool
  optionalDown : Bool
  final : UnitAction
  deriving DecidableEq, Repr

private def header : String := "\n    pub fn legal_actions(&self, player: Player) -> Result<Vec<Action>, EngineError> {\n"
private def decisionStart := tokens "self.ensure_active_turn(player)?; if let Some(decision) = &self.state.pending_decision { if decision.player != player { return Err(EngineError::ActOutOfTurn); } return Ok(vec!["
private def pendingStart := tokens "]); } if let Some(pending_raise) = &self.state.pending_raise { let mut actions = vec!["
private def cardStart := tokens "]; if self.re_raise_available(player) { let next_value = next_raise_after(pending_raise.to).expect(\"re-raise should have a next ladder step\"); actions.push(Action::Raise { to: next_value }); } return Ok(actions); } let mut actions = Vec::new(); for card in self.state.hands.player(player) { actions.push(Action::"
private def hiddenStart := tokens "{ card_id: card.id.clone(), }); if self.hidden_play_allowed() { actions.push(Action::"
private def finalStart := tokens "{ card_id: card.id.clone(), }); } } if self.raise_available(player) { if let Some(next_value) = next_raise_after(self.state.hand_value) { actions.push(Action::Raise { to: next_value }); } } actions.push(Action::"
private def ending := tokens "); Ok(actions)"

/-- Parse a nonempty list of unit actions, retaining the delimiter for the
next production and accepting an optional trailing comma. -/
private def readVector : List String → Option (List UnitAction × List String)
  | "Action" :: ":" :: ":" :: name :: "," :: rest => do
    let a ← readUnit name
    match rest with
    | "]" :: _ => some ([a],rest)
    | _ =>
      let (as,tail) ← readVector rest
      some (a :: as,tail)
  | "Action" :: ":" :: ":" :: name :: "]" :: rest => do
    let a ← readUnit name
    some ([a],"]" :: rest)
  | _ => none

private def renderVector (as : List UnitAction) (trailing : Bool) : List String :=
  ((as.map fun a => ["Action",":",":",a.name]).intersperse [","]).flatten ++
    (if trailing then [","] else [])

private def render (pr : MenuSyntax) (decisionComma pendingComma : Bool) : List String :=
  decisionStart ++ renderVector pr.decision decisionComma ++
  pendingStart ++ renderVector pr.pending pendingComma ++ cardStart ++ [cardName pr.firstDown] ++
  hiddenStart ++ [cardName pr.optionalDown] ++ finalStart ++ [pr.final.name] ++ ending

private def infer (ts : List String) : Option MenuSyntax := do
  let afterDecisionStart ← consume decisionStart ts
  let (decision,afterDecision) ← readVector afterDecisionStart
  let afterPendingStart ← consume pendingStart afterDecision
  let (pending,afterPending) ← readVector afterPendingStart
  let afterCardStart ← consume cardStart afterPending
  let firstDown ← afterCardStart.head? >>= readDown
  let afterHiddenStart ← consume hiddenStart afterCardStart.tail
  let optionalDown ← afterHiddenStart.head? >>= readDown
  let afterFinalStart ← consume finalStart afterHiddenStart.tail
  let final ← afterFinalStart.head? >>= readUnit
  let _ ← consume ending afterFinalStart.tail
  some ⟨decision,pending,firstDown,optionalDown,final⟩

/-- Check the original complete token sequence against the inferred syntax,
including every operand, guard call, error, and return. -/
def parseTokens (ts : List String) : Option MenuSyntax := do
  let pr ← infer ts
  if ts = render pr true false ∨ ts = render pr false false ∨
      ts = render pr true true ∨ ts = render pr false true then some pr else none

theorem parse_tokens_sound {ts : List String} {pr : MenuSyntax} (ok : parseTokens ts = some pr) :
    ∃ firstComma secondComma, ts = render pr firstComma secondComma := by
  unfold parseTokens at ok
  cases inferred : infer ts <;> simp [inferred, Option.bind] at ok
  rename_i syn
  obtain ⟨matched,rfl⟩ := ok
  rcases matched with eq | eq | eq | eq
  · exact ⟨true,false,eq⟩
  · exact ⟨false,false,eq⟩
  · exact ⟨true,true,eq⟩
  · exact ⟨false,true,eq⟩

def parseSource (src : String) : Option MenuSyntax := do
  let body ← functionBody src header
  parseTokens (lexAux body [])

theorem parse_source_sound {src : String} {pr : MenuSyntax} (ok : parseSource src = some pr) :
    ∃ body firstComma secondComma, lexAux body [] = render pr firstComma secondComma ∧
      ∃ before after, src.toList = before ++ header.toList ++ body ++ "\n    }".toList ++ after := by
  unfold parseSource at ok
  cases located : functionBody src header <;> simp [located,Option.bind] at ok
  rename_i body
  obtain ⟨a,b,eq⟩ := parse_tokens_sound ok
  exact ⟨body,a,b,eq,functionBody_sound located⟩

def actual : MenuSyntax := ⟨[.acceptEleven,.foldEleven,.concede],
  [.acceptRaise,.fold,.concede],false,true,.concede⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem parsed_engine_source : parseSource engineSource = some actual := by decide

/-- Iterate a handed card vector as the Rust loop does, appending each
individual action in order. -/
def pushCards (pr : MenuSyntax) (hidden : Bool) : List Held → List Action
  | [] => []
  | c :: cs => ([Action.card c.id pr.firstDown] ++
      (if hidden then [.card c.id pr.optionalDown] else [])) ++ pushCards pr hidden cs

private theorem pushCards_eq (pr : MenuSyntax) (hidden : Bool) (cards : List Held) :
    pushCards pr hidden cards = cards.flatMap (fun c =>
      if hidden then [.card c.id pr.firstDown,.card c.id pr.optionalDown]
      else [.card c.id pr.firstDown]) := by
  induction cards with
  | nil => rfl
  | cons c rest ih => cases hidden <;> simp [pushCards,ih]

/-- The pending branch's `expect` is represented by outer `none`, distinct
from the engine errors carried by `Except`. The guarded ordinary optional
raise does not panic when the ladder has no successor. -/
def eval (pr : MenuSyntax) (h : Hand) (p : Seat) : Option (Except Error (List Action)) :=
  match evalGuard actualProgram.guard h p with
  | .error e => some (.error e)
  | .ok _ => match h.phase with
    | .decision q => some (if q ≠ p then .error .outOfTurn else .ok (pr.decision.map UnitAction.action))
    | .pending o =>
      let actions := pr.pending.map UnitAction.action
      if VerifiedOffer.rawCounterAvailable h p then
        match RustExtracted.nextRaise o.target.points with
        | some target => some (.ok (actions ++ [.raiseTo target]))
        | none => none
      else some (.ok actions)
    | _ =>
      let actions := pushCards pr (hiddenAllowed h) (h.hands p)
      let actions := if VerifiedOffer.rawFreshAvailable h p then
        match RustExtracted.nextRaise h.stake.points with
        | some target => actions ++ [.raiseTo target]
        | none => actions
      else actions
      some (.ok (actions ++ [pr.final.action]))

/-- The full menu, with ordering and errors, agrees with the typed model.
In particular the pending raise's Rust `expect` never panics. -/
theorem eval_model (h : Hand) (p : Seat) : eval actual h p = some (RustTransitionModel.legal h p) := by
  unfold eval RustTransitionModel.legal
  rw [show evalGuard actualProgram.guard h p = ensureActive h p from RustDispatch.guard_eq h p]
  cases turn : ensureActive h p with
  | error e => rfl
  | ok u =>
    have live : h.winner = none := by
      cases ph : h.phase <;> simp [ensureActive,Hand.winner,ph] at *
    rw [VerifiedOffer.raw_fresh_eq h p live,VerifiedOffer.raw_counter_eq]
    cases ph : h.phase with
    | decision q => rfl
    | pending o =>
      by_cases available : reRaiseAvailable h p = true
      · simp only [available, ↓reduceIte]
        cases next : RustExtracted.nextRaise o.target.points with
        | none => simp [reRaiseAvailable, ph, next] at available
        | some target => rfl
      · have no : reRaiseAvailable h p = false := Bool.eq_false_iff.mpr available
        simp [no,actual,UnitAction.action]
    | play | done =>
      rw [pushCards_eq]
      by_cases available : raiseAvailable h p = true
      · simp only [available, ↓reduceIte]
        cases RustExtracted.nextRaise h.stake.points <;> simp [actual, UnitAction.action]
      · have no : raiseAvailable h p = false := Bool.eq_false_iff.mpr available
        simp [no,actual,UnitAction.action]

/-- Actual parsed source evaluates to the Lean query on every valid hand. -/
theorem source_query (h : Hand) (p : Seat) (v : Valid h) :
    (parseSource engineSource).bind (fun pr => eval pr h p) = some (h.query p) := by
  rw [parsed_engine_source]
  change eval actual h p = _
  rw [eval_model,RustTransitionEquivalence.legal_actions h p v]


/-- Check the helper call bodies used by the source interpreter. The hand
selector refers to the two typed inventory vectors, without performing a Rust
indexing operation on arbitrary integers. The ladder uses first position and
checked successor lookup; vector allocation and library implementation remain
outside the restricted model. -/
def helpersChecked (src state rules lib : String) : Bool :=
  let activeGuard := do
    let body ← functionBody src guardHeader
    parseGuard (lexAux body [])
  activeGuard == some actualProgram.guard &&
  VerifiedOffer.recognizesHelper src VerifiedOffer.freshHeader VerifiedOffer.freshRender &&
  VerifiedOffer.recognizesHelper src VerifiedOffer.counterHeader VerifiedOffer.counterRender &&
  VerifiedOffer.recognizesHelper src "\n    fn hidden_play_allowed(&self) -> bool {\n"
    (tokens "!self.state.completed_rounds.is_empty()") &&
  VerifiedOffer.recognizesHelper state "\n    pub fn player(&self, player: Player) -> &[Card] {\n"
    (tokens "match player { 0 => &self.zero, 1 => &self.one, _ => &[], }") &&
  (match seekChars "\npub(crate) fn next_raise_after(value: u8) -> Option<u8> {\n".toList rules.toList with
    | none => false
    | some after => match untilChars "\n}".toList after [] with
      | none => false
      | some body => lexAux body [] == tokens
          "RAISE_LADDER.iter().position(|step| *step == value).and_then(|index| RAISE_LADDER.get(index + 1).copied())") &&
  (bodyLines lib.toList).any (· == tokens "pub const RAISE_LADDER: [u8; 5] = [1, 3, 6, 9, 12];") &&
  VerifiedOffer.matchTargetDeclaration lib

def stateSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/state.rs")
def rulesSource : String := include_str (Truco.RustInputs.root / "crates/truco-engine/src/rules.rs")

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem helpers_checked : helpersChecked engineSource stateSource rulesSource VerifiedOffer.librarySource = true := by decide

/-- The source computation refuses to execute if any checked helper body or
constant has drifted. The score-eleven comparison itself stays at the rule
helper boundary; VerifiedRulesScore supplies its independent source proof. -/
def checkedQuery (src state rules lib : String) (h : Hand) (p : Seat) : Option (Except Error (List Action)) :=
  if helpersChecked src state rules lib then (parseSource src).bind (fun pr => eval pr h p) else none

theorem checked_query {src state rules lib : String}
    (parsed : parseSource src = some actual) (helpers : helpersChecked src state rules lib = true)
    (h : Hand) (p : Seat) (v : Valid h) :
    checkedQuery src state rules lib h p = some (h.query p) := by
  simp [checkedQuery,helpers,parsed,eval_model,RustTransitionEquivalence.legal_actions h p v]

theorem source_query_full (h : Hand) (p : Seat) (v : Valid h) :
    checkedQuery engineSource stateSource rulesSource VerifiedOffer.librarySource h p = some (h.query p) :=
  checked_query parsed_engine_source helpers_checked h p v

end Truco.VerifiedMenu
