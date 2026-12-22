import Truco.Reachability
import Truco.RustTransitionEquivalence

/-! Typed match adapter for the review version of game_match.rs. The Rust
match caches the next dealer, score and winner even when a hand is seated.
The equality below includes these fields, including on repeated deals. -/
namespace Truco.RustMatch
open Engine RustEquivalence RustTransitionEquivalence

structure State where
  dealer : Seat
  score : Scores
  winner : Option Seat
  hand : Option Hand

def encode (x : Game) : State := ⟨x.dealer,x.score,champion x.score,x.hand⟩

def initial (d : Seat) (s : Scores) : Except Error State :=
  if s true > 12 || s false > 12 || (s true == 12 && s false == 12) then .error .invalidState
  else .ok ⟨d,s,RustExtracted.scoreWinner s,none⟩

theorem new_match (d : Seat) (s : Scores) : initial d s = (newGame d s).map encode := by
  simp [initial,newGame,validScores,score_winner,Bind.bind,Except.bind,Pure.pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw]
  split <;> split <;> first | rfl | omega

def fresh (d : Seat) (s : Scores) (t : Card) (cs : Hands) : Hand :=
  { dealer := d, score := s, turnup := t, hands := cs
    stake := if RustExtracted.startingValue s == 3 then .three else .one
    phase := ((RustExtracted.decisionPlayer s).map Phase.decision).getD .play }

private theorem fresh_eq (d : Seat) (s : Scores) (t : Card) (cs : Hands) :
    fresh d s t cs = deal d s t cs := by
  unfold fresh
  rw [eleven_decision,starting_value d s t cs]
  unfold deal
  split <;> rfl

/-- Specialization of the input checks to an empty board with a live score. -/
def legalDeal (t : Card) (cs : Hands) : Prop :=
  (cs true).length = 3 ∧ (cs false).length = 3 ∧
  ((cs true ++ cs false).map Held.id).Nodup ∧
  (t :: (cs true ++ cs false).map Held.face).Nodup

instance (t : Card) (cs : Hands) : Decidable (legalDeal t cs) := by
  unfold legalDeal; infer_instance

def start (x : State) (t : Card) (cs : Hands) : Except Error State :=
  if x.winner.isSome then .error .matchOver
  else if x.hand.any (fun h => h.winner.isNone) then .error .inProgress
  else if legalDeal t cs then .ok {x with hand := some (fresh x.dealer x.score t cs)}
  else .error .invalidState

private theorem new_hand (d : Seat) (s : Scores) (t : Card) (cs : Hands)
    (live : champion s = none) :
    newHand d s t cs = if legalDeal t cs then .ok (deal d s t cs) else .error .invalidState := by
  have unique : (deal d s t cs).distinct ↔
      ((cs true ++ cs false).map Held.id).Nodup ∧
      (t :: (cs true ++ cs false).map Held.face).Nodup := by
    simp [Hand.distinct,Hand.inventory,Hand.plays,deal]
  have low : ∀ p, s p < 12 := by
    unfold champion at live
    split at live
    · contradiction
    split at live
    · contradiction
    intro p; cases p <;> omega
  split
  · rename_i ok
    exact fresh_iff.mpr ⟨rfl,deal_valid low (by intro p; cases p; exact ok.2.1; exact ok.1)
      (unique.mpr ok.2.2)⟩
  · rename_i bad
    have no : (deal d s t cs).shape = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      obtain ⟨_,_,cnt,u⟩ := shape_iff.mp ok
      simp [Hand.count,deal] at cnt
      exact bad ⟨cnt.2,cnt.1,unique.mp u⟩
    simp [newHand,Hand.validate,no,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw]

private theorem active (x : Game) :
    x.hand.any (fun h => h.winner.isNone) = x.actor.isSome := by
  cases x with
  | waiting => rfl
  | seated h =>
    cases ph : h.phase <;> simp [Game.hand,Game.actor,Hand.actor,Hand.winner,ph]

theorem start_hand (x : Game) (t : Card) (cs : Hands) :
    start (encode x) t cs = (x.start t cs).map encode := by
  simp only [start,encode,active,Game.start,Bind.bind,Except.bind,Pure.pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw,fresh_eq]
  cases e : champion x.score with
  | some => rfl
  | none =>
    rw [new_hand _ _ _ _ e]
    cases x.actor <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
      ↓reduceIte,Except.bind,Except.map]
    split
    · have nw : (deal x.dealer x.score t cs).winner = none := by
        simp only [Hand.winner,deal]; cases chooser x.score <;> rfl
      change _ = Except.ok (encode (.seated (deal x.dealer x.score t cs)))
      change _ = Except.ok (State.mk
        (if (deal x.dealer x.score t cs).winner.isSome then !x.dealer else x.dealer)
        x.score (champion x.score) (some (deal x.dealer x.score t cs)))
      rw [nw,e]
      rfl
    · rfl

def sync (x : State) (h : Hand) : State :=
  ⟨if h.winner.isSome then RustExtracted.otherPlayer h.dealer else x.dealer,
    h.score,RustExtracted.scoreWinner h.score,some h⟩

def act (x : State) (p : Seat) (a : Action) : Except Error State :=
  match x.hand with
  | none => .error .noHand
  | some h => (RustTransitionModel.apply h p a).map (sync x)

theorem apply_action (x : Game) (p : Seat) (a : Action) (v : x.valid) :
    act (encode x) p a = (x.step p a).map encode := by
  cases x with
  | waiting => rfl
  | seated h =>
    simp only [act,encode,Game.step,Game.hand,RustTransitionEquivalence.apply_action h p a v,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    cases e : h.step p a with
    | error => rfl
    | ok g =>
      have turn := (accepted e).1
      have live : h.winner = none := by
        cases ph : h.phase <;> simp [Hand.actor,Hand.winner,ph] at turn ⊢
      simp [Except.map,sync,encode,Game.dealer,Game.score,Game.hand,
        score_winner,other_player,live,(conservation e).2.2]

def query (x : State) (p : Seat) (strategic : Bool) : Except Error (List Action) :=
  match x.hand with
  | none => .error .noHand
  | some h => if strategic then RustTransitionModel.strategic h p else RustTransitionModel.legal h p

theorem actions (x : Game) (p : Seat) (strategic : Bool) (v : x.valid) :
    query (encode x) p strategic = x.query p strategic := by
  cases x with
  | waiting => rfl
  | seated h =>
    cases strategic
    · exact legal_actions h p v
    · exact strategic_actions h p v

def command (x : State) : Command → Except Error State
  | .start t cs => start x t cs
  | .act p a => act x p a

def run (x : State) : List Command → Except Error State
  | [] => .ok x
  | c :: cs => (command x c).bind fun y => run y cs

theorem run_eq (x : Game) (cs : List Command) (v : x.valid) :
    run (encode x) cs = (replay x cs).map encode := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have eq : command (encode x) c = (Command.run x c).map encode := by
      cases c with
      | start => exact start_hand _ _ _
      | act => exact apply_action _ _ _ v
    rw [run,replay,eq]
    cases ok : Command.run x c with
    | error => rfl
    | ok y =>
      have event : Event x y := by
        cases c with
        | start => exact .start ok
        | act => exact .act ok
      exact ih y (match_progress v event).1

/-- The very same commands witness reachability in both semantics. -/
theorem accepted_replay {x : SavedGame} {g : Game} (ok : loadGame x = .ok g) :
    ∃ d s commands actual, initial d s = .ok (encode (.waiting d s)) ∧
      run (encode (.waiting d s)) commands = .ok (encode actual) ∧
      replay (.waiting d s) commands = .ok actual ∧ Reproduces actual g := by
  obtain ⟨d,s,cs,a,freshOk,path,rel⟩ := accepted_snapshot_replay ok
  have v : (Game.waiting d s).valid := by
    simp [newGame,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at freshOk
    exact freshOk
  exact ⟨d,s,cs,a,by rw [new_match,freshOk]; rfl,by rw [run_eq _ _ v,path]; rfl,path,rel⟩

/-- Match::from_state with its embedded engine loader parameterized. -/
def fromState (read : Export → Except Error Hand) (x : SavedGame) : Except Error State :=
  if x.score true > 12 || x.score false > 12 || (x.score true == 12 && x.score false == 12) then
    .error .invalidState
  else if x.winner != RustExtracted.scoreWinner x.score then .error .invalidState
  else match x.current with
    | none => .ok ⟨x.dealer,x.score,x.winner,none⟩
    | some e => (read e).bind fun h =>
      if h.score true != x.score true || h.score false != x.score false then .error .invalidState
      else if RustExtracted.scoreWinner h.score != x.winner then .error .invalidState
      else if x.dealer != (if h.winner.isSome then RustExtracted.otherPlayer h.dealer else h.dealer)
        then .error .invalidState
      else .ok ⟨x.dealer,x.score,x.winner,some h⟩

private theorem same_scores (a b : Scores) :
    (a true != b true || a false != b false) = true ↔ a ≠ b := by
  simp
  constructor
  · rintro (ne|ne) rfl <;> contradiction
  · intro ne
    apply Classical.byContradiction
    intro neither
    simp at neither
    exact ne (funext fun p => by cases p; exact neither.2; exact neither.1)

theorem from_state (read : Export → Except Error Hand) (agree : ∀ e, read e = restore e)
    (x : SavedGame) : fromState read x = (loadGame x).map encode := by
  have bad : (x.score true > 12 || x.score false > 12 ||
      (x.score true == 12 && x.score false == 12)) = true ↔ ¬validScores x.score = true := by
    simp [validScores]; omega
  simp only [fromState,bad,score_winner,other_player,agree,loadGame,Bind.bind,Except.bind,
    Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,same_scores]
  by_cases good : validScores x.score = true
  · by_cases win : x.winner = champion x.score
    · simp only [good,win,not_true_eq_false,↓reduceIte,true_and,Except.bind]
      cases cur : x.current with
      | none =>
        simp [newGame,good,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map,encode,
          Game.score,Game.dealer,Game.hand]
      | some e =>
        simp only [ne_eq,not_true_eq_false,↓reduceIte]
        cases r : restore e with
        | error => rfl
        | ok h =>
          by_cases sc : h.score = x.score
          · cases wh : h.winner.isSome <;> cases hd : h.dealer <;> cases xd : x.dealer <;>
              simp [wh,hd,xd,Except.bind,sc,Game.score,Game.dealer,Game.hand,encode,Except.map]
          · have unequal := (same_scores h.score x.score).mpr sc
            have fail : ¬(((Game.seated h).dealer = x.dealer ∧
                (Game.seated h).score true = x.score true) ∧
                (Game.seated h).score false = x.score false) := by
              rintro ⟨⟨_,a⟩,b⟩
              exact sc (funext fun p => by cases p; exact b; exact a)
            simp only [unequal,fail,↓reduceIte]
            rfl
    · simp [good,win,Except.map]
  · simp [good,Except.map]

end Truco.RustMatch
