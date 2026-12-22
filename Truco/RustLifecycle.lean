import Truco.CachedReplay
import Truco.VerifiedValidator
import Truco.VerifiedPlaySources

/-! Constructor and match lifecycle semantics. The Rust input seat is numeric;
successful states use the already established representation of validated
seats and card faces. The source witnesses are in RustLifecycleSource. -/
namespace Truco.RustLifecycle
open Engine RustEquivalence RustTransitionModel RustTransitionEquivalence

def inputSeat : Nat → Option Seat
  | 0 => some true
  | 1 => some false
  | _ => none

def initial (id : Nat) (s : Scores) : Except Error RustMatchModel.State :=
  if s true > 12 || s false > 12 || (s true == 12 && s false == 12) then
    .error .invalidState
  else match inputSeat id with
    | none => .error .invalidState
    | some d => .ok ⟨d,s,none,RustExtracted.scoreWinner s⟩

theorem initial_eq (id : Nat) (s : Scores) :
    initial id s = match inputSeat id with
      | none => .error .invalidState
      | some d => (newGame d s).map RustMatchModel.encode := by
  have seat_eq (d : Seat) :
      (if s true > 12 || s false > 12 || (s true == 12 && s false == 12) then
        Except.error Error.invalidState else Except.ok
          (RustMatchModel.State.mk d s none (RustExtracted.scoreWinner s))) =
        (newGame d s).map RustMatchModel.encode := by
    have eq := RustMatch.new_match d s
    unfold RustMatch.initial at eq
    by_cases bad : (s true > 12 || s false > 12 || (s true == 12 && s false == 12)) = true
    · rw [if_pos bad] at eq ⊢
      cases result : newGame d s <;> simp [result,Except.map] at eq ⊢
      exact eq
    · rw [if_neg bad] at eq ⊢
      cases result : newGame d s with
      | error e => simp [result,Except.map] at eq
      | ok g =>
        simp only [result,Except.map,Except.ok.injEq] at eq ⊢
        rw [← RustMatchModel.encode_caches g, ← eq]
        rfl
  match id with
  | 0 => exact seat_eq true
  | 1 => exact seat_eq false
  | _+2 => unfold initial inputSeat; split <;> rfl

structure FreshFields where
  hand : Hand
  leader : Seat
  next : Option Seat

def freshFields (d : Seat) (s : Scores) (t : Card) (cs : Hands) : FreshFields :=
  let leader := RustExtracted.otherPlayer d
  let pending := RustExtracted.decisionPlayer s
  let hand : Hand := {
    dealer := d, score := s, turnup := t, hands := cs
    stake := if RustExtracted.startingValue s == 3 then .three else .one
    phase := (pending.map Phase.decision).getD .play }
  ⟨hand, leader, some (pending.getD leader)⟩

theorem fresh_fields (d : Seat) (s : Scores) (t : Card) (cs : Hands) :
    freshFields d s t cs = ⟨deal d s t cs, (!d), (deal d s t cs).actor⟩ := by
  unfold freshFields
  rw [other_player,eleven_decision,starting_value d s t cs]
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp [deal,chooser,a,b,Stake.points,Hand.actor,Hand.cardTurn,Hand.leader]

/-- Engine::new_hand calls from_state, which normalizes before running the
live validation and initializes all winner/leader caches. -/
noncomputable def newHand (id : Nat) (s : Scores) (t : Card) (cs : Hands) :
    Except Error (Hand × Caches) := do
  let d ← match inputSeat id with
    | none => .error .invalidState
    | some d => .ok d
  let fields := freshFields d s t cs
  let h ← RustExtracted.normalizeTyped fields.hand
  let _ ← RustValidator.validateNormalized h fields.leader fields.next none
  return (h, ⟨fields.next,fields.leader,RustExtracted.firstLeader h.dealer h.rounds,none,none⟩)

theorem new_hand_eq (d : Seat) (s : Scores) (t : Card) (cs : Hands) :
    newHand (if d then 0 else 1) s t cs = (Engine.newHand d s t cs).map (fun h => (h,cached h)) := by
  have nd : (deal d s t cs).normalize = deal d s t cs := by
    unfold Hand.normalize deal
    cases chooser s <;> simp <;> split <;> rfl
  have lc : (deal d s t cs).leadConsistent = true := rfl
  have nm := normalize_if_consistent (deal d s t cs) lc
  rw [nd] at nm
  have nor : ∀ w, (deal d s t cs).phase = .done w →
      (deal d s t cs).stake = .one → (deal d s t cs).last = none := by
    intro w _ _
    rfl
  have val := RustValidator.validate_normalized (deal d s t cs) (!d) (deal d s t cs).actor none nor
  have noTerminal : ∀ x, (deal d s t cs).validate (deal d s t cs).actor = .ok x →
      champion s = none := by
    intro x valid
    have v := (validated.mp valid).1
    have noWinner : (deal d s t cs).winner = none := by
      unfold Hand.winner deal
      cases chooser s <;> rfl
    have result := v.status.result
    rw [noWinner] at result
    exact result.1
  have input : inputSeat (if d then 0 else 1) = some d := by cases d <;> rfl
  simp only [newHand,input,Bind.bind,Except.bind,fresh_fields,nm]
  rw [val]
  simp only [Pure.pure,Except.pure]
  have leader : (deal d s t cs).leader = !d := rfl
  rw [← leader]
  unfold RustValidator.checked Engine.newHand
  simp only [beq_self_eq_true,Bool.not_true,↓reduceIte,Bind.bind,Except.bind,
    Pure.pure,Except.pure]
  cases check : (deal d s t cs).validate (deal d s t cs).actor with
  | error err => rfl
  | ok u =>
    cases u
    have win := noTerminal () check
    have v := (validated.mp check).1
    have noWinner : (deal d s t cs).winner = none := by
      unfold Hand.winner deal
      cases chooser s <;> rfl
    simp only [check,Except.bind,Except.map]
    rw [RustTransitionEquivalence.cache_fields _ v]
    simp only [show (deal d s t cs).score = s from rfl,win,noWinner,leader]
    simp [RustExtracted.firstLeader,deal,other_player]

theorem new_hand_invalid_seat (id : Nat) (invalid : 2 ≤ id) (s : Scores) (t : Card) (cs : Hands) :
    newHand id s t cs = .error .invalidState := by
  match id with
  | 0 | 1 => omega
  | _+2 => rfl

/-- Match::start_hand, including its check order, followed by insertion of
the freshly constructed engine. A dealer already stored in a Match is valid. -/
noncomputable def start (x : RustMatchModel.State) (t : Card) (cs : Hands) :
    Except Error RustMatchModel.State :=
  if x.winner.isSome then .error .matchOver
  else if x.current.any (fun c => !c.2.handWinner.isSome) then .error .inProgress
  else (newHand (if x.nextDealer then 0 else 1) x.score t cs).map
      (fun h => {x with current := some h})

theorem start_eq (x : Game) (t : Card) (cs : Hands) :
    start (RustMatchModel.encode x) t cs = (x.start t cs).map RustMatchModel.encode := by
  have active : (RustMatchModel.encode x).current.any (fun c => !c.2.handWinner.isSome) = x.actor.isSome := by
    cases x with
    | waiting => rfl
    | seated h =>
      cases ph : h.phase <;> simp [RustMatchModel.encode, Game.hand,Game.actor,cached,Hand.actor,ph]
  unfold start
  rw [active]
  simp only [RustMatchModel.encode,score_winner,Game.start,Bind.bind,Except.bind,
    Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw,new_hand_eq]
  split
  · rfl
  split
  · rfl
  cases check : Engine.newHand x.dealer x.score t cs with
  | error e => rfl
  | ok h =>
    obtain ⟨eq,v⟩ := fresh_iff.mp check
    subst h
    have nw : (deal x.dealer x.score t cs).winner = none := by
      unfold Hand.winner deal
      cases chooser x.score <;> rfl
    change Except.ok (RustMatchModel.State.mk x.dealer x.score
      (some (deal x.dealer x.score t cs, cached (deal x.dealer x.score t cs))) (champion x.score)) =
      Except.ok (RustMatchModel.State.mk
        (if (deal x.dealer x.score t cs).winner.isSome then !x.dealer else x.dealer)
        x.score (some (deal x.dealer x.score t cs, cached (deal x.dealer x.score t cs)))
        (RustExtracted.scoreWinner x.score))
    simp [nw,score_winner]

/-- Match::sync_from_active_hand's empty case is a no-op; its present
case updates only the score, winner and (after termination) next dealer. -/
def synchronize (x : RustMatchModel.State) : RustMatchModel.State :=
  match x.current with
  | none => x
  | some (h,c) => RustMatchModel.sync x h c

theorem synchronize_eq (x : Game) (v : x.valid) :
    synchronize (RustMatchModel.encode x) = RustMatchModel.encode x := by
  cases x with
  | waiting => rfl
  | seated h => cases won : h.winner.isSome <;> simp [synchronize,RustMatchModel.encode,RustMatchModel.sync,
      cache_fields h v, Game.score, Game.hand, Game.dealer, score_winner, other_player,won]

/-- A complete sequence of actual lifecycle commands, using the constructor
directly on every occurrence of start rather than the projected constructor. -/
noncomputable def executeAll (x : RustMatchModel.State) : List Command → Except Error RustMatchModel.State
  | [] => .ok x
  | c :: cs => (match c with
    | .start t hands => start x t hands
    | .act p a => RustMatchModel.step x p a).bind fun y => executeAll y cs

theorem execute_all_eq (x : Game) (commands : List Command) (valid : x.valid) :
    executeAll (RustMatchModel.encode x) commands =
      (Engine.replay x commands).map RustMatchModel.encode := by
  induction commands generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have eq : (match c with
      | .start t hands => start (RustMatchModel.encode x) t hands
      | .act p a => RustMatchModel.step (RustMatchModel.encode x) p a) =
        (Command.run x c).map RustMatchModel.encode := by
      cases c with
      | start => exact start_eq _ _ _
      | act => exact RustMatchEquivalence.match_step _ _ _ valid
    rw [executeAll.eq_def, Engine.replay]
    dsimp only
    rw [eq]
    cases e : Command.run x c with
    | error => rfl
    | ok y =>
      have event : Event x y := by
        cases c with
        | start => exact .start e
        | act => exact .act e
      exact ih y (match_progress valid event).1

end Truco.RustLifecycle
