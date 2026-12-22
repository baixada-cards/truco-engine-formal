import Truco.Completeness
import Truco.Observation

namespace Truco.Engine

/-- Independent scorecard formulation of the Rust round-counting rule. -/
def tally (first : Seat) (rs : List (Option Seat)) : Option Seat :=
  let winsZero := rs.count (some true)
  let winsOne := rs.count (some false)
  if 2 ≤ winsZero then some true
  else if 2 ≤ winsOne then some false
  else if 2 ≤ rs.length ∧ winsZero = 1 ∧ winsOne = 0 ∧ none ∈ rs then some true
  else if 2 ≤ rs.length ∧ winsOne = 1 ∧ winsZero = 0 ∧ none ∈ rs then some false
  else if rs.length = 3 then
    if winsZero = 1 ∧ winsOne = 1 then rs.findSome? id else some first
  else none

private theorem possibilities (r : Option Seat) : r = none ∨ r = some false ∨ r = some true := by
  cases r with
  | none => simp
  | some p => cases p <;> simp

theorem tally_agrees (first : Seat) (rs : List (Option Seat)) (bound : rs.length ≤ 3) :
    outcome first rs = tally first rs := by
  match rs with
  | [] => rfl
  | [a] => rcases possibilities a with rfl|rfl|rfl <;> rfl
  | [a,b] =>
    rcases possibilities a with rfl|rfl|rfl <;>
      rcases possibilities b with rfl|rfl|rfl <;> cases first <;> decide
  | [a,b,c] =>
    rcases possibilities a with rfl|rfl|rfl <;>
      rcases possibilities b with rfl|rfl|rfl <;>
      rcases possibilities c with rfl|rfl|rfl <;> cases first <;> decide
  | _::_::_::_::_ => simp at bound

theorem needs_third (f : Seat) (a b : Option Seat) :
    outcome f [a,b] = none ↔ (a = none ∧ b = none) ∨
      ∃ p, a = some p ∧ b = some (!p) := by
  have ex (P : Seat → Prop) : (∃ p, P p) ↔ P false ∨ P true := by
    constructor
    · rintro ⟨_|_,hp⟩ <;> simp [hp]
    · rintro (hp|hp)
      · exact ⟨false,hp⟩
      · exact ⟨true,hp⟩
  rw [ex]
  rcases possibilities a with rfl|rfl|rfl <;>
    rcases possibilities b with rfl|rfl|rfl <;> cases f <;> decide

theorem no_fourth {h : Hand} {p : Seat} (v : Valid h) (act : h.actor = some p) :
    h.rounds.length < 3 := by
  have n := (status_live v.status act).2.2
  unfold Hand.verdict at n
  match e : h.rounds with
  | [] | [_] | [_,_] => simp
  | _::_::_::_ => simp [e,outcome] at n

theorem tie_rule (f : Seat) :
    outcome f [none,none,none] = some f ∧
    ∀ p, outcome f [some p,some (!p),none] = some p := by
  constructor
  · cases f <;> rfl
  · intro p; cases f <;> cases p <;> rfl

theorem reply (h : Hand) (a b : Play) (ph : h.phase = .play) :
    let r : Round := ⟨h.leader,comparePlays h.turnup.rank a b,[a,b]⟩
    let z := h.resolve a b
    z.rounds = h.rounds ++ [r] ∧ z.lead = none ∧ z.leader = r.winner.getD h.leader ∧
    z.winner = z.verdict ∧
    match z.verdict with
    | some w => z.actor = none ∧ z.score w = min 12 (h.score w + h.stake.points)
    | none => z.actor = some z.leader ∧ z.score = h.score := by
  dsimp only
  unfold Hand.resolve
  dsimp only
  split <;> rename_i e <;>
    simp only [Hand.close,Hand.winner,Hand.actor,Hand.cardTurn,replace,Hand.verdict,List.map_append,List.map_cons,List.map_nil] at e ⊢ <;>
    simp [ph,e,Hand.leader,List.getLast?_append,Round.next]

theorem first_play (h : Hand) (c : Held) (d : Bool) (ph : h.phase = .play) (l : h.lead = none) :
    let z := h.put h.leader c d
    z.actor = some (!h.leader) ∧ z.lead = some ⟨h.leader,c,d⟩ ∧
      z.score = h.score ∧ z.rounds = h.rounds := by
  simp [Hand.put,ph,l,Hand.actor,Hand.cardTurn,Hand.leader]

theorem actor_has_card {h : Hand} {p : Seat} (v : Valid h) (act : h.actor = some p)
    (ph : h.phase = .play) : 0 < (h.hands p).length := by
  have n := no_fourth v act
  have c := v.count p
  have q : h.lead.map Play.player ≠ some p := by
    cases l : h.lead with
    | none => simp
    | some b =>
      simp [Hand.actor,ph,Hand.cardTurn,l] at act
      simp [act]
  simp [Hand.count,q] at c
  omega

theorem strategic_progress {h : Hand} {p : Seat} (v : Valid h) (act : h.actor = some p) :
    ∃ a g, a ∈ h.strategic p ∧ h.step p a = .ok g := by
  suffices ∃ a g, a ≠ .concede ∧ h.step p a = .ok g by
    obtain ⟨a,g,n,ok⟩ := this
    exact ⟨a,g,strategic_iff.mpr ⟨legal_iff.mpr ⟨g,ok⟩,n⟩,ok⟩
  cases ph : h.phase with
  | done => simp [Hand.actor,ph] at act
  | decision q =>
    simp [Hand.actor,ph] at act
    subst q
    exact ⟨_,_,by decide,(eleven_answers ph).1⟩
  | pending o =>
    simp only [Hand.actor,ph,Option.some.injEq] at act
    subst p
    exact ⟨_,_,by decide,(pending_answers o ph).1⟩
  | play =>
    have n := actor_has_card v act ph
    obtain ⟨c,mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos n)
    have turn : h.cardTurn = p := by simpa [Hand.actor,ph] using act
    exact ⟨.card c.id false,_,by simp,(step_iff v.unique).mpr
      ⟨act,.put c false ph turn mem (by simp)⟩⟩

/-- Compare face-up plays directly by the written rule, independently
of the engine's compact strength numbers. -/
def compareFaces (t : Rank) (a b : Card) : Result :=
  if a.rank = wild t then
    if b.rank = wild t then trick a.suit.val b.suit.val else .win
  else if b.rank = wild t then .lose else trick a.rank.val b.rank.val

theorem face_order (t : Rank) (a b : Card) :
    trick (visible false (level t a)) (visible false (level t b)) = compareFaces t a b := by
  by_cases x : a.rank = wild t
  · by_cases y : b.rank = wild t
    · simp [compareFaces,x,y,trick,visible,gt_iff_lt,wild_order t a b x y,wild_order t b a y x]
    · have lt := wild_beats_plain t a b x y
      simp [compareFaces,x,y,trick,visible,lt]
  · by_cases y : b.rank = wild t
    · have lt := wild_beats_plain t b a y x
      simp [compareFaces,x,y,trick,visible,lt,gt_iff_lt,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
    · simp [compareFaces,x,y,trick,visible,gt_iff_lt,plain_order t a b x y,plain_order t b a y x]

end Truco.Engine
