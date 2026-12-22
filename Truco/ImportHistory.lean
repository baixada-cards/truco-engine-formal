import Truco.RustImport
import Truco.Wire

namespace Truco.Engine.Wire

/-- Follow the actual decoder's success branch. This does not assume that
the source JSON was canonical or that Rust serde interprets it identically. -/
theorem decoded_snapshot {j : Lean.Json} {g : Game} (ok : readGame j = .ok g) :
    ∃ x, loadGame x = .ok g := by
  unfold readGame at ok
  cases a : seat (field j "next_dealer") <;>
    simp only [a,Bind.bind,Except.bind] at ok
  · contradiction
  cases b : pair num (field j "score") <;> simp only [b] at ok
  · contradiction
  cases c : optional seat (field j "winner") <;> simp only [c] at ok
  · contradiction
  cases d : optional readExport (field j "current_hand") <;> simp only [d] at ok
  · contradiction
  exact ⟨_,ok⟩

theorem accepted_json_replay {j : Lean.Json} {g : Game} (ok : readGame j = .ok g) :
    ∃ d s commands actual, newGame d s = .ok (.waiting d s) ∧
      replay (.waiting d s) commands = .ok actual ∧ Reproduces actual g := by
  obtain ⟨_,loaded⟩ := decoded_snapshot ok
  exact accepted_snapshot_replay loaded

end Truco.Engine.Wire

namespace Truco.RustMatch
open Engine

/-- From imported data through every subsequent command, including rejections.
The two sides return the same first error or the same resulting match. -/
theorem load_and_run (x : SavedGame) (cs : List Command) :
    (load x).bind (fun state => run state cs) =
      ((loadGame x).bind (fun game => replay game cs)).map encode := by
  rw [load_eq]
  cases e : loadGame x with
  | error => rfl
  | ok g => exact run_eq g cs (load_valid e).1

end Truco.RustMatch
