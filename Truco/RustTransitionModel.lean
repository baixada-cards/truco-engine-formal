import Truco.RustExtracted

/-! Restricted translation of `engine.rs` checked by rust_extract.py. Rust's
redundant caches are projected out here. A `Hand` is the representation of the
remaining fields, with validated stakes as `Stake`, seats as `Seat`, and a
current round containing at most one play as `Option Play`. The independently
translated rule helpers supply transition calculations. No Lean transition
or legal-menu function is called by this model. -/
namespace Truco.RustTransitionModel

open Engine


-- Rust's cached original leader and current leader on a consistent history.
def originalLeader (h : Hand) : Seat := RustExtracted.firstLeader h.dealer h.rounds

def ordinaryLeader (h : Hand) : Seat := RustExtracted.expectedLeader h.dealer h.rounds

def ordinaryTurn (h : Hand) : Seat :=
  match h.lead with
  | none => ordinaryLeader h
  | some a => RustExtracted.otherPlayer a.player

def nextPlayer (h : Hand) : Option Seat :=
  match h.phase with
  | .play => some (ordinaryTurn h)
  | .pending o => some (RustExtracted.otherPlayer o.bySeat)
  | .decision q => some q
  | .done _ => none

-- Engine::ensure_active_turn. In Rust these read cached raw fields.
def ensureActive (h : Hand) (p : Seat) : Except Error Unit :=
  match h.phase with
  | .done _ => .error .handOver
  | _ => if nextPlayer h = some p then .ok () else .error .outOfTurn

def hiddenAllowed (h : Hand) : Bool := !h.rounds.isEmpty

def raiseAvailable (h : Hand) (p : Seat) : Bool :=
  match h.phase with
  | .play => h.stake.points < 12 && !RustExtracted.eleven h.score && h.last != some p
  | _ => false

def reRaiseAvailable (h : Hand) (p : Seat) : Bool :=
  match h.phase with
  | .pending o => (RustExtracted.nextRaise o.target.points).isSome && o.bySeat != p && h.last != some p
  | _ => false

-- Convert a successfully extracted numeric target into the validated
-- representation; the Rust field itself has type u8.
def stakeOf (n : Nat) : Option Stake :=
  ([.one, .three, .six, .nine, .twelve] : List Stake).find? (fun k => k.points == n)

def nextStake (k : Stake) : Option Stake := (RustExtracted.nextRaise k.points).bind stakeOf

-- Rust removes by the first matching id. List.erase on that selected card
-- is exactly the same operation since no earlier card can have that id.
def removeById (cards : List Held) (id : String) : Option (Held × List Held) :=
  match cards with
  | [] => none
  | c :: cs => if c.id = id then some (c, cs) else
    (removeById cs id).map (fun (card, rest) => (card, c :: rest))

-- Engine::end_hand, projected onto Hand's non-cache fields.
def endHand (h : Hand) (w : Seat) (points : Nat) : Hand :=
  { h with phase := .done w, score := RustExtracted.awardScore h.score w points }

-- Engine::resolve_round, after the second card is removed/played.
def resolveRound (h : Hand) (a b : Play) : Hand :=
  let r : Round := ⟨ordinaryLeader h, RustExtracted.compare h.turnup.rank a b, [a,b]⟩
  let z := { h with rounds := h.rounds ++ [r], lead := none }
  match RustExtracted.winner (originalLeader h) (z.rounds.map Round.winner) with
  | none => z
  | some w => endHand z w h.stake.points

-- Engine::apply_play, only after ensure_active_turn.
def applyPlay (h : Hand) (p : Seat) (id : String) (down : Bool) : Except Error Hand :=
  match h.phase with
  | .decision _ => .error .decisionPending
  | .pending _ => .error .raisePending
  | _ =>
    if down && !hiddenAllowed h then .error .hideFirst else
    match removeById (h.hands p) id with
    | none => .error .missingCard
    | some (card, rest) =>
      let z := { h with hands := fun q => if q = p then rest else h.hands q }
      let b : Play := ⟨p,card,down⟩
      match h.lead with
      | none => .ok { z with lead := some b }
      | some a => .ok (resolveRound z a b)

-- Engine::apply_raise, including error precedence and re-raise base.
def applyRaise (h : Hand) (p : Seat) (to : Nat) : Except Error Hand :=
  match h.phase with
  | .decision _ => .error .cannotRaise
  | _ =>
    if RustExtracted.eleven h.score then .error .cannotRaise else
    let (available, prev) := match h.phase with
      | .pending o => (reRaiseAvailable h p, o.target)
      | _ => (raiseAvailable h p, h.stake)
    if !available then .error .cannotRaise else
    match nextStake prev with
    | none => .error .cannotRaise
    | some target =>
      if to ≠ target.points then .error .wrongTarget else
      .ok { h with phase := .pending ⟨p,prev,target⟩, last := some p }

-- Engine::apply_action and the five response/concession routines.
def apply (h : Hand) (p : Seat) (action : Action) : Except Error Hand :=
  match ensureActive h p with
  | .error e => .error e
  | .ok () =>
    match action with
    | .card id d => applyPlay h p id d
    | .raiseTo n => applyRaise h p n
    | .acceptRaise => match h.phase with
      | .pending o => .ok { h with phase := .play, stake := o.target }
      | _ => .error .noRaise
    | .fold => match h.phase with
      | .pending o => .ok (endHand h o.bySeat o.previous.points)
      | _ => .error .noRaise
    | .acceptEleven => match h.phase with
      | .decision _ => .ok { h with phase := .play, stake := .three }
      | _ => .error .noDecision
    | .foldEleven => match h.phase with
      | .decision q => .ok (endHand h (RustExtracted.otherPlayer q) 1)
      | _ => .error .noDecision
    | .concede =>
      let value := match h.phase with
        | .pending o => o.previous
        | _ => h.stake
      .ok (endHand h (RustExtracted.otherPlayer p) value.points)

-- Engine::legal_actions, order preserved. The Rust Vec< Action > is
-- represented as a Lean list without sharing Hand.menu or Hand.choices.
def legal (h : Hand) (p : Seat) : Except Error (List Action) :=
  match ensureActive h p with
  | .error e => .error e
  | .ok () => match h.phase with
    | .decision q =>
      if q ≠ p then .error .outOfTurn else .ok [.acceptEleven,.foldEleven,.concede]
    | .pending o =>
      let actions := [.acceptRaise,.fold,.concede]
      if reRaiseAvailable h p then
        .ok (actions ++ ((RustExtracted.nextRaise o.target.points).map Action.raiseTo).toList)
      else .ok actions
    | _ =>
      let cardActions := (h.hands p).flatMap fun c =>
        if hiddenAllowed h then [.card c.id false,.card c.id true] else [.card c.id false]
      let raises := if raiseAvailable h p then ((RustExtracted.nextRaise h.stake.points).map Action.raiseTo).toList else []
      .ok (cardActions ++ raises ++ [.concede])

def strategic (h : Hand) (p : Seat) : Except Error (List Action) :=
  (legal h p).map (List.filter (· != .concede))


/-- The redundant Rust state fields, kept explicitly for the mutation proof. -/
structure Caches where
  next : Option Seat
  leader : Seat
  first : Seat
  handWinner : Option Seat
  matchWinner : Option Seat
  deriving DecidableEq, Repr

def cached (h : Hand) : Caches :=
  ⟨nextPlayer h, ordinaryLeader h, originalLeader h,
    (match h.phase with | .done w => some w | _ => none), RustExtracted.scoreWinner h.score⟩

def endCaches (c : Caches) (w : Seat) (score : Scores) : Caches :=
  { c with next := none, handWinner := some w, matchWinner := RustExtracted.scoreWinner score }

-- Each assignment mirrors the corresponding Rust body. `g` supplies the
-- new score after the translated award; the winning seat is computed here
-- from the Rust branch and the original leader cache, not from g.phase.
def updateCaches (h : Hand) (c : Caches) (p : Seat) (a : Action) (g : Hand) : Caches :=
  match a with
  | .card id down => match h.lead with
    | none => { c with next := some (RustExtracted.otherPlayer p) }
    | some first =>
      match removeById (h.hands p) id with
      | none => c -- unreachable when apply returned success
      | some (card, _) =>
        let second : Play := ⟨p,card,down⟩
        let won := RustExtracted.compare h.turnup.rank first second
        let leader := won.getD c.leader
        let roundWinners := h.rounds.map Round.winner ++ [won]
        let z := { c with leader := leader }
        match RustExtracted.winner c.first roundWinners with
        | none => { z with next := some leader }
        | some w => endCaches z w g.score
  | .raiseTo _ => { c with next := some (RustExtracted.otherPlayer p) }
  | .acceptRaise => { c with next := some (match h.lead with
      | none => c.leader
      | some a => RustExtracted.otherPlayer a.player) }
  | .acceptEleven => { c with next := some c.leader }
  | .fold => match h.phase with
    | .pending offer => endCaches c offer.bySeat g.score
    | _ => c
  | .foldEleven => match h.phase with
    | .decision q => endCaches c (RustExtracted.otherPlayer q) g.score
    | _ => c
  | .concede => endCaches c (RustExtracted.otherPlayer p) g.score

/-- Explicit Rust-cache entry point. An error returns no mutation. -/
def applyCached (h : Hand) (c : Caches) (p : Seat) (a : Action) : Except Error (Hand × Caches) :=
  if c.handWinner.isSome then .error .handOver
  else if c.next ≠ some p then .error .outOfTurn
  else match apply h p a with
    | .error e => .error e
    | .ok g => .ok (g,updateCaches h c p a g)


-- Engine::new_hand constructs these fields before calling from_state.
-- `stakeOf` can fail only outside the validated constant representation.
def newHandFields (dealer : Seat) (s : Scores) (t : Card) (hands : Hands) : Option (Hand × Caches) := do
  let stake ← stakeOf (RustExtracted.startingValue s)
  let decision := RustExtracted.decisionPlayer s
  let leader := RustExtracted.otherPlayer dealer
  let hand : Hand := ⟨dealer,s,t,hands,stake,(decision.map Phase.decision).getD .play,[],none,none⟩
  let caches : Caches := ⟨some (decision.getD leader),leader,leader,none,none⟩
  pure (hand,caches)

/-- Sequential Rust calls stop at the first error. -/
def replay (h : Hand) (c : Caches) : List (Seat × Action) → Except Error (Hand × Caches)
  | [] => .ok (h,c)
  | (p,a) :: rest => match applyCached h c p a with
    | .error e => .error e
    | .ok (g,c') => replay g c' rest

end Truco.RustTransitionModel
