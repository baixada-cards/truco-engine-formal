import Truco.RustWire

namespace Truco.RustWire
open Lean Engine

/-- A numeric field is accepted exactly when its unsigned integer payload
fits Rust's u8. This includes players and raise targets before validation. -/
theorem byte_iff (j : Json) (n : Nat) :
    Wire.num j = .ok n ↔ j.getNat? = .ok n ∧ n < 256 := by
  cases e : j.getNat? with
  | error msg =>
    simp [Wire.num,e,Except.mapError,Bind.bind,Except.bind]
  | ok k =>
    by_cases b : k ≤ 255 <;>
      simp [Wire.num,e,Except.mapError,Bind.bind,Except.bind,b,Pure.pure,Except.pure,
        throw,throwThe,MonadExceptOf.throw] <;> omega

theorem seat_iff (j : Json) (p : Seat) :
    Wire.seat j = .ok p ↔ j.getNat? = .ok (if p then 0 else 1) := by
  have raw : ∀ n : Nat, n < 256 → (Wire.num j = .ok n ↔ j.getNat? = .ok n) := by
    intro n h; rw [byte_iff, and_iff_left h]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, ← raw 0 (by decide), ← raw 1 (by decide)]
  all_goals
    unfold Wire.seat
    cases Wire.num j with
    | error => simp [Bind.bind,Except.bind]
    | ok n =>
      match n with
      | 0 | 1 | _+2 => simp [Bind.bind,Except.bind,Pure.pure,Except.pure,
          throw,throwThe,MonadExceptOf.throw]

theorem stake_iff (j : Json) (k : Stake) :
    Wire.stake j = .ok k ↔ j.getNat? = .ok k.points := by
  have bound : k.points < 256 := by cases k <;> decide
  have raw := byte_iff j k.points
  rw [and_iff_left bound] at raw
  rw [← raw]
  unfold Wire.stake
  cases Wire.num j with
  | error => simp [Bind.bind,Except.bind]
  | ok n =>
    cases k <;> simp [Stake.points,Bind.bind,Except.bind,Pure.pure,Except.pure,
      throw,throwThe,MonadExceptOf.throw] <;> split <;> simp_all

end Truco.RustWire
