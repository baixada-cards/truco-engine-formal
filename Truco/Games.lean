import Truco.Boundary

namespace Truco.Engine
variable {x y : Game} {t : Card} {cs : Hands} {p : Seat} {a : Action} {h g : Hand}

def Game.valid : Game → Prop
  | .waiting _ s => validScores s = true
  | .seated h => Valid h

theorem start_iff : x.start t cs = .ok y ↔ champion x.score = none ∧ x.actor = none ∧
    y = .seated (deal x.dealer x.score t cs) ∧ Valid (deal x.dealer x.score t cs) := by
  simp [Game.start,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  cases e : newHand x.dealer x.score t cs with
  | ok h =>
    obtain ⟨rfl,v⟩ := fresh_iff.mp e
    cases f : champion x.score <;> cases n : x.actor <;> simp [v] <;> exact eq_comm
  | error err =>
    have n : ¬ Valid (deal x.dealer x.score t cs) := by
      intro v
      have q := fresh_iff.mpr ⟨rfl,v⟩
      rw [e] at q
      contradiction
    split <;> simp_all
    split <;> simp_all

theorem game_step : x.step p a = .ok y ↔
    ∃ h g, x = .seated h ∧ y = .seated g ∧ h.step p a = .ok g := by
  cases x with
  | waiting => simp [Game.step,Game.hand,throw,throwThe,MonadExceptOf.throw]
  | seated h =>
    cases e : h.step p a <;> simp [Game.step,Game.hand,e,Bind.bind,Except.bind,Pure.pure,
      Except.pure,eq_comm]
    all_goals constructor <;> rintro ⟨z,rfl,rfl⟩ <;> simp

theorem terminal_match (v : x.valid) (decided : (champion x.score).isSome) :
    x.start t cs = .error .matchOver ∧ ¬ ∃ y, x.step p a = .ok y := by
  constructor
  · simp [Game.start,decided,throw,throwThe,MonadExceptOf.throw,Bind.bind,Except.bind]
  · rintro ⟨y,e⟩
    obtain ⟨h,g,rfl,rfl,ok⟩ := game_step.mp e
    have n := (status_live (show Valid h from v).status (accepted ok).1).1
    simp [Game.score,n] at decided

theorem dealer_rotation (ok : h.step p a = .ok g) :
    (Game.seated g).dealer = if g.winner.isSome then !h.dealer else h.dealer := by
  simp [Game.dealer,(conservation ok).2.2]

/-- In a live game both scores are strictly below twelve. A new deal
uses less than 210 units, reserved between successive scoring events. -/
def Game.fuel (x : Game) :=
  (24 - (x.score true + x.score false)) * 211 +
  match x with
  | .waiting .. => 210
  | .seated h => if h.winner.isSome then 210 else h.fuel

inductive Event : Game → Game → Prop where
  | start {x y t cs} : x.start t cs = .ok y → Event x y
  | act {x y p a} : x.step p a = .ok y → Event x y

theorem before_deal (idle : x.actor = none) :
    x.fuel = (24 - (x.score true + x.score false)) * 211 + 210 := by
  cases x with
  | waiting => rfl
  | seated h =>
    cases e : h.phase <;> simp [Game.actor,Game.hand,Game.fuel,Hand.actor,Hand.winner,e] at idle ⊢

theorem match_progress (v : x.valid) (e : Event x y) :
    y.valid ∧ y.fuel < x.fuel := by
  cases e with
  | @start turn cards ok =>
    obtain ⟨_,idle,rfl,good⟩ := start_iff.mp ok
    refine ⟨good,?_⟩
    rw [before_deal idle]
    let z := deal x.dealer x.score turn cards
    have le := (fuel_bounds z).1
    have count : z.remaining ≤ 6 := by
      have c := good.count true
      have d := good.count false
      change z.count true = 3 at c
      change z.count false = 3 at d
      unfold Hand.count at c d
      unfold Hand.remaining
      omega
    have w : z.winner = none := by
      simp only [z,deal,Hand.winner]
      cases chooser x.score <;> rfl
    change (24 - (x.score true + x.score false)) * 211 +
      (if z.winner.isSome then 210 else z.fuel) < _
    simp only [w,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    omega
  | act ok =>
    obtain ⟨h,g,rfl,rfl,q⟩ := game_step.mp ok
    have good : Valid h := v
    refine ⟨valid_step good q,?_⟩
    have act := (accepted q).1
    have live := (status_live good.status act).1
    have w : h.winner = none := by
      cases ph : h.phase <;> simp [Hand.actor,Hand.winner,ph] at act ⊢
    simp only [Game.fuel,Game.score,w,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    rcases score_after q with ⟨win,same⟩|⟨winner,k,win,other,award⟩
    · simp [win,same,decreases q]
    · have bd := stake_bound k
      simp only [champion] at live
      split at live
      · contradiction
      split at live
      · contradiction
      cases winner <;> simp [win] at other award ⊢ <;> omega

inductive History : Game → Game → Nat → Prop where
  | nil (x) : History x x 0
  | cons {x y z n} : Event x y → History y z n → History x z (n+1)

theorem finite_match {n : Nat} (v : x.valid) (t : History x y n) :
    y.valid ∧ n + y.fuel ≤ x.fuel := by
  induction t with
  | nil => simp [v]
  | cons step _ ih =>
    obtain ⟨valid,lt⟩ := match_progress v step
    obtain ⟨good,le⟩ := ih valid
    exact ⟨good,by omega⟩

theorem valid_scores {h : Hand} (v : Valid h) : validScores h.score = true := by
  have r := v.status.result
  simp only [validScores,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨v.status.bound _,v.status.bound _⟩,?_⟩
  cases e : h.winner with
  | none =>
    rw [e] at r
    have no := r.1
    unfold champion at no
    split at no
    · contradiction
    simp; omega
  | some p =>
    rw [e] at r
    have low : h.score (!p) < 12 := by
      simp only [Hand.finishedTerms,Bool.and_eq_true,decide_eq_true_eq] at r
      exact r.1.1.1.1.2
    cases p <;> simp at low ⊢ <;> omega

theorem game_roundtrip (v : x.valid) :
    ∃ y, loadGame x.save = .ok y ∧ y.valid ∧ y.view = x.view ∧
      ∀ p, y.playerView p = x.playerView p := by
  cases x with
  | waiting d s =>
    refine ⟨.waiting d s,?_,v,rfl,fun _ => rfl⟩
    simp [loadGame,newGame,Game.save,Game.hand,Game.score,Game.dealer,Pure.pure,Except.pure,Bind.bind,Except.bind,show validScores s = true from v]
  | seated h =>
    have u : Valid h := v
    obtain ⟨r,_,_⟩ := roundtrip u
    refine ⟨.seated h.normalize,?_,(restored.mp r).2.1,normalized_view u,?_⟩
    · simp [loadGame,valid_scores u,Game.save,Game.hand,Game.dealer,Game.score,r,Bind.bind,Except.bind,
        Pure.pure,Except.pure,Hand.normalize,Hand.winner]
    · intro q
      change ((q,(Game.seated h.normalize).view,some (h.normalize.hands q))) = _
      rw [normalized_view u]
      rw [hands_normal u.unique]
      rfl

end Truco.Engine
