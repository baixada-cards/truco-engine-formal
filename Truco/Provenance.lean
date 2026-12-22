import Truco.Games

namespace Truco.Engine

/-- Real transitions record both plays of each completed round. Empty round
records are supported only for abbreviated imports. -/
def Hand.completeRounds (h : Hand) : Prop :=
  ∀ r ∈ h.rounds, r.plays.length = 2

def Game.completeRounds : Game → Prop
  | .waiting .. => True
  | .seated h => h.completeRounds

theorem completeRounds_step {h g : Hand} {p : Seat} {a : Action}
    (full : h.completeRounds) (ok : h.step p a = .ok g) :
    g.completeRounds := by
  cases implements ok with
  | put c d _ _ _ _ =>
    have appendFull (r : Round) (two : r.plays.length = 2) :
        ∀ z ∈ h.rounds ++ [r], z.plays.length = 2 := by
      intro z mem
      rcases List.mem_append.mp mem with m | m
      · exact full z m
      · simp at m
        simpa [m] using two
    unfold Hand.put
    split
    · exact full
    · unfold Hand.resolve
      dsimp only
      split <;> exact appendFull _ rfl
  | _ => exact full

theorem completeRounds_event {x y : Game} (full : x.completeRounds)
    (event : Event x y) : y.completeRounds := by
  cases event with
  | start ok =>
    obtain ⟨_,_,rfl,_⟩ := start_iff.mp ok
    simp [Game.completeRounds,Hand.completeRounds,deal]
  | act ok =>
    obtain ⟨h,g,rfl,rfl,step⟩ := game_step.mp ok
    exact completeRounds_step full step

theorem completeRounds_history {x y : Game} {n : Nat}
    (full : x.completeRounds) (history : History x y n) : y.completeRounds := by
  induction history with
  | nil => exact full
  | cons event _ ih => exact ih (completeRounds_event full event)

theorem waiting_completeRounds {d : Seat} {s : Scores} {y : Game} {n : Nat}
    (history : History (.waiting d s) y n) : y.completeRounds :=
  completeRounds_history (x := .waiting d s) True.intro history

/-- A true deal starts with six private cards. Every reachable hand keeps
all six, including played and concealed cards. -/
def Game.completeInventory : Game → Prop
  | .waiting .. => True
  | .seated h => h.inventory.length = 6

theorem completeInventory_event {x y : Game} (full : x.completeInventory)
    (event : Event x y) : y.completeInventory := by
  cases event with
  | start ok =>
    obtain ⟨_,_,rfl,v⟩ := start_iff.mp ok
    have a := v.count true
    have b := v.count false
    simp [Hand.count,deal] at a b
    simp [Game.completeInventory,Hand.inventory,Hand.plays,deal,a,b]
  | act ok =>
    obtain ⟨h,g,rfl,rfl,step⟩ := game_step.mp ok
    have len := (conservation step).1.length_eq
    exact len.symm.trans full

theorem completeInventory_history {x y : Game} {n : Nat}
    (full : x.completeInventory) (history : History x y n) : y.completeInventory := by
  induction history with
  | nil => exact full
  | cons event _ ih => exact ih (completeInventory_event full event)

theorem waiting_completeInventory {d : Seat} {s : Scores} {y : Game} {n : Nat}
    (history : History (.waiting d s) y n) : y.completeInventory :=
  completeInventory_history (x := .waiting d s) True.intro history

end Truco.Engine
