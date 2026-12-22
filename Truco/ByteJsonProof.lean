import Truco.ByteJson

namespace Truco.ByteJson
open Lean

theorem whitespace_empty (xs : Bytes) :
    skipSpace xs = [] ↔ ∀ b ∈ xs, whitespace b = true := by
  induction xs with
  | nil => simp [skipSpace]
  | cons b bs ih =>
    by_cases h : whitespace b = true
    · simp [skipSpace,h,ih]
    · simp [skipSpace,h]

/-- Successful parsing validates the entire byte sequence and leaves no
non-whitespace after the parsed value. -/
theorem parse_complete (bs : ByteArray) (j : Json) (ok : parse bs = some j) :
    String.validateUTF8 bs = true ∧
    ∃ rest, readValue (4 * bs.toList.length + 1) 127 (bs.toList.map UInt8.toNat) = some (j,rest) ∧
      ∀ b ∈ rest, whitespace b = true := by
  unfold parse at ok
  cases utf : String.validateUTF8 bs with
  | false => simp [utf] at ok
  | true =>
    simp [utf,Bind.bind,Option.bind] at ok
    cases e : readValue (4 * bs.toList.length + 1) 127 (bs.toList.map UInt8.toNat) with
    | none => simp [e] at ok
    | some result =>
      rcases result with ⟨value,rest⟩
      simp [e] at ok
      rcases ok with ⟨empty,rfl⟩
      exact ⟨rfl,rest,rfl,(whitespace_empty rest).mp empty⟩

theorem digit_bound {b n : Nat} (h : digit b = some n) : n < 10 := by
  unfold digit at h
  split at h
  · simp at h
    rename_i range
    simp at range
    omega
  · contradiction

theorem hex_bound {b n : Nat} (h : hex b = some n) : n < 16 := by
  unfold hex at h
  repeat' first | (split at h) | (simp at h)
  all_goals simp_all <;> omega

private theorem hex4_bound {xs rest : Bytes} {n : Nat} (h : hex4 xs = some (n,rest)) :
    n < 0x10000 := by
  match xs with
  | a :: b :: c :: d :: tail =>
    cases ea : hex a <;> cases eb : hex b <;> cases ec : hex c <;> cases ed : hex d <;>
      simp [hex4,ea,eb,ec,ed,Bind.bind,Option.bind] at h
    rename_i va vb vc vd
    have ha := hex_bound ea
    have hb := hex_bound eb
    have hc := hex_bound ec
    have hd := hex_bound ed
    omega
  | [] | [_] | [_,_] | [_,_,_] => simp [hex4] at h

/-- Every successful Unicode escape denotes a scalar value, ruling out
both unpaired UTF-16 surrogates and out-of-range code points. -/
theorem unicode_scalar {xs rest : Bytes} {n : Nat} (ok : unicodeEscape xs = some (n,rest)) :
    Char.isValidCharNat n := by
  unfold unicodeEscape at ok
  cases h : hex4 xs with
  | none => simp [h,Bind.bind,Option.bind] at ok
  | some pair =>
    rcases pair with ⟨high,tail⟩
    have highBound := hex4_bound h
    simp [h,Bind.bind,Option.bind] at ok
    split at ok
    · rename_i range
      try simp at range
      cases tail with
      | nil => simp at ok
      | cons slash rem =>
        by_cases es : slash = 92
        · subst slash
          cases rem with
          | nil => simp at ok
          | cons u suffix =>
            by_cases eu : u = 117
            · subst u
              cases l : hex4 suffix with
              | none => simp [l,Bind.bind,Option.bind] at ok
              | some pair =>
                rcases pair with ⟨low,after⟩
                simp [l,Bind.bind,Option.bind] at ok
                unfold Char.isValidCharNat
                omega
            · simp [eu] at ok
        · simp [es] at ok
    · rename_i notHigh
      try simp at notHigh
      split at ok
      · contradiction
      · rename_i notLow
        simp at notLow ok
        unfold Char.isValidCharNat
        omega

/-- Decimal digit scanning consumes a prefix of digits, returns the
untouched suffix, and counts exactly the consumed bytes. -/
theorem digits_prefix (initial : Nat) (xs : Bytes) :
    ∃ pre, xs = pre ++ (digits initial xs).rest ∧
      pre.length = (digits initial xs).count ∧
      ∀ b ∈ pre, ∃ n, digit b = some n ∧ n < 10 := by
  induction xs generalizing initial with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons b bs ih =>
    cases d : digit b with
    | none => exact ⟨[],by simp [digits,d],by simp [digits,d],by simp⟩
    | some n =>
      obtain ⟨pre,eq,len,all⟩ := ih (initial * 10 + n)
      refine ⟨b :: pre,?_,?_,?_⟩
      · simp [digits,d,← eq]
      · simp [digits,d,len]
      · intro x mem
        rcases List.mem_cons.mp mem with rfl|inside
        · exact ⟨n,d,digit_bound d⟩
        · exact all x inside

/-- All floating lexical forms retain a positive exponent; this prevents
the wire's integer-only field decoder from accepting e.g. 1e0 or 0.0. -/
theorem floating_exponent (neg : Bool) (m : Nat) (shift : Int) :
    0 < (floatingNumber neg m shift).exponent := by
  by_cases small : m = 0 ∨ (toString m).length + shift < -324
  · simp [floatingNumber,small]
  · by_cases pos : shift ≥ 0
    · simp [floatingNumber,small,pos]
    · simp [floatingNumber,small,pos,Int.natAbs_pos]
      omega

theorem lexical_float_exponent (neg : Bool) (m frac : Nat) (f e : Bool)
    (exp : Int) (n : JsonNumber) (lexical : f = true ∨ e = true)
    (ok : numberValue neg m frac f e exp = some n) : 0 < n.exponent := by
  rcases lexical with rfl|rfl <;> simp [numberValue] at ok
  all_goals rw [← ok]; exact floating_exponent _ _ _

theorem positive_integer_value (n : Nat) (bound : n < 2^64) :
    numberValue false n 0 false false 0 = some (JsonNumber.fromNat n) := by
  simp [numberValue,Nat.not_le.mpr bound,JsonNumber.fromNat]

theorem negative_zero_lexical :
    numberValue true 0 0 false false 0 = some ⟨0,1⟩ := by rfl

/-- Json.getNat? rejects the floating-token representation even when its
decimal value is an exact nonnegative integer. -/
theorem nonzero_exponent_not_nat (n : JsonNumber) (pos : n.exponent > 0) :
    (Json.num n).getNat?.isOk = false := by
  cases n with
  | mk m exponent =>
    cases exponent
    · contradiction
    · cases m <;> rfl

theorem lexical_float_not_nat (neg : Bool) (m frac : Nat) (f e : Bool)
    (exp : Int) (n : JsonNumber) (lexical : f = true ∨ e = true)
    (ok : numberValue neg m frac f e exp = some n) :
    (Json.num n).getNat?.isOk = false :=
  nonzero_exponent_not_nat n (lexical_float_exponent neg m frac f e exp n lexical ok)

/-- Fractional accumulation keeps the significand in the native Rust u64
range, or stops consuming digits exactly when it would exceed that range. -/
theorem fraction_prefix_bound (sig : Nat) (xs : Bytes) (bound : sig < 2^64) :
    (fractionPrefix sig xs).1 < 2^64 := by
  induction xs generalizing sig with
  | nil => exact bound
  | cons b bs ih =>
    cases d : digit b with
    | none => simpa [fractionPrefix,d] using bound
    | some n =>
      by_cases overflow : 2^64 ≤ sig * 10 + n
      · simpa [fractionPrefix,d,overflow] using bound
      · simpa [fractionPrefix,d,overflow] using ih (sig * 10 + n) (Nat.lt_of_not_ge overflow)

theorem exact_binary64_integer (n : Nat) (small : n.log2 ≤ 52) :
    roundedBinary64Nat n = n := by
  simp [roundedBinary64Nat,Nat.sub_eq_zero_of_le small,Nat.mod_one]

theorem negative_exponent_finite (sig : Nat) (exp : Int) (neg : exp < 0) :
    finiteMagnitude sig exp = true := by simp [finiteMagnitude,neg]

theorem positive_exponent_overflow (sig : Nat) (exp : Int)
    (nonzero : sig ≠ 0) (large : 308 < exp) :
    finiteMagnitude sig exp = false := by
  simp [finiteMagnitude,nonzero,large]
  omega

/-- An exponent overflow is rejected even inside an otherwise ignored
object member. The proof uses the bounded-order branch, not an enormous
arbitrary-precision exponentiation. -/
theorem overflow_999 : readNumber [49,101,57,57,57] = none := by rfl

end Truco.ByteJson
