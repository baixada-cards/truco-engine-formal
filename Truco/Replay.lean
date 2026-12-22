import Truco.Observation

namespace Truco.Engine

inductive Command where
  | start (turn : Card) (cards : Hands)
  | act (p : Seat) (a : Action)

def Command.run (x : Game) : Command → Except Error Game
  | .start t cs => x.start t cs
  | .act p a => x.step p a

/-- Replay stops at the first failure. No import or state replacement is allowed. -/
def replay (x : Game) : List Command → Except Error Game
  | [] => .ok x
  | c :: cs => (Command.run x c).bind fun y => replay y cs

theorem history_iff_replay {x y : Game} {n : Nat} :
    History x y n ↔ ∃ cs, cs.length = n ∧ replay x cs = .ok y := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons e _ ih =>
      obtain ⟨cs,rfl,ok⟩ := ih
      cases e with
      | @start t cards good =>
        exact ⟨.start t cards :: cs,rfl,by simp [replay,Command.run,good,Except.bind,ok]⟩
      | @act p a good =>
        exact ⟨.act p a :: cs,rfl,by simp [replay,Command.run,good,Except.bind,ok]⟩
  · rintro ⟨cs,rfl,h⟩
    induction cs generalizing x with
    | nil =>
      simp [replay] at h
      subst y
      exact .nil _
    | cons c cs ih =>
      cases e : Command.run x c with
      | error err => simp [replay,e,Except.bind] at h
      | ok z =>
        simp only [replay,e,Except.bind] at h
        refine .cons ?_ (ih h)
        cases c with
        | start => exact .start e
        | act => exact .act e

/-- Record the actual post-state at every successful command. -/
def record (x : Game) : List Command → Except Error (List (Command × Game) × Game)
  | [] => .ok ([],x)
  | c :: cs => (Command.run x c).bind fun y =>
      (record y cs).map fun (log,z) => ((c,y) :: log,z)

theorem record_replay (x : Game) (cs : List Command) :
    (record x cs).map Prod.snd = replay x cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [record,replay]
    cases Command.run x c with
    | error => rfl
    | ok y =>
      simp only [Except.bind]
      rw [← ih y]
      cases record y cs <;> rfl

/-- A player remembers their own actions and sees the table and menu after
each command. The initial dealer and score are public parameters. -/
def frame (q : Seat) (c : Command) (x : Game) :=
  let own := match c with
    | .act p a => if p = q then some a else none
    | .start .. => none
  (own,x.hand.map (fun h => observe h q))

def transcript (q : Seat) (log : List (Command × Game)) :=
  log.map fun entry => frame q entry.1 entry.2

theorem transcript_prefix (q : Seat) (xs ys : List (Command × Game)) (n : Nat)
    (same : transcript q xs = transcript q ys) :
    transcript q (xs.take n) = transcript q (ys.take n) := by
  simpa [transcript,List.map_take] using congrArg (List.take n) same

theorem hidden_extension (xs ys : List (Command × Game)) (h : Hand) (p : Seat) (c d : Held)
    (same : transcript (!p) xs = transcript (!p) ys) :
    transcript (!p) (xs ++ [(.act p (.card c.id true), .seated (h.put p c true))]) =
    transcript (!p) (ys ++ [(.act p (.card d.id true), .seated (h.put p d true))]) := by
  unfold transcript at *
  simp only [List.map_append,same,List.map_cons,List.map_nil]
  have ne : p ≠ !p := by cases p <;> decide
  simp [frame,ne,Game.hand,hidden_choice h p c d]

private theorem hidden_result {h g : Hand} {p : Seat} {id : String}
    (ok : h.step p (.card id true) = .ok g) :
    ∃ c : Held, id = c.id ∧ g = h.put p c true := by
  generalize e : Action.card id true = a at ok
  cases implements ok with
  | put c d _ _ _ _ =>
    cases e
    exact ⟨c,rfl,rfl⟩
  | stop w k a why => subst a; simp at why
  | _ => contradiction

/-- From a shared hand, either accepted face-down action gives the opponent
the same transcript through this move, including the resulting legal menu. -/
theorem hidden_step {xs ys : List (Command × Game)} {h g k : Hand} {p : Seat}
    {i j : String} (same : transcript (!p) xs = transcript (!p) ys)
    (left : h.step p (.card i true) = .ok g)
    (right : h.step p (.card j true) = .ok k) :
    transcript (!p) (xs ++ [(.act p (.card i true), .seated g)]) =
    transcript (!p) (ys ++ [(.act p (.card j true), .seated k)]) := by
  obtain ⟨c,rfl,rfl⟩ := hidden_result left
  obtain ⟨d,rfl,rfl⟩ := hidden_result right
  exact hidden_extension xs ys h p c d same

end Truco.Engine
