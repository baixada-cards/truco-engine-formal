import Truco.ByteJsonProof
import Truco.WirePrimitives

/-! The unsigned-byte projection of the default serde_json number parser.
Float branches can be abstracted to failure because the Value number visitor
retains their tag and the serde u8 visitor rejects that tag, independent of
float rounding, lexical validity or overflow. -/
namespace Truco.SerdeInteger
open Lean ByteJson

/-- The checked overflow macro before the native u64 multiply/add. -/
def overflow (a b c : Nat) : Bool := a ≥ c / 10 && (a > c / 10 || b > c % 10)

theorem overflow_iff (a b c : Nat) (digit : b < 10) :
    overflow a b c = true ↔ c < a * 10 + b := by
  have divmod := Nat.mod_add_div c 10
  have remainder := Nat.mod_lt c (by decide : 0 < 10)
  simp [overflow]
  omega

inductive NumberTag where
  | unsigned (n : Nat)
  | signed (n : Int)
  | float

/-- The native cast to i64 followed by wrapping_neg preserves the corresponding
64-bit modular bit pattern, then interprets its high bit as a sign. -/
def wrappingNeg (m : Nat) : Int :=
  let bits : Nat := (2^64 - m) % 2^64
  if bits < 2^63 then (bits : Int) else (bits : Int) - 2^64

theorem wrappingNeg_negative (m : Nat) (range : m < 2^64) :
    wrappingNeg m < 0 ↔ 0 < m ∧ m ≤ 2^63 := by
  by_cases zero : m = 0
  · subst m; simp [wrappingNeg]
  · have bits : (2^64 - m) % 2^64 = 2^64 - m := Nat.mod_eq_of_lt (by omega)
    unfold wrappingNeg
    rw [bits]
    dsimp only
    split <;> omega

/-- The ordinary Value Number path preserves U64 and strictly negative I64
tags. A finite float retains F64, and an invalid one fails before the visitor.
Keeping only that tag suffices for unsigned-byte conversion. -/
def numberTag (positive : Bool) (m : Nat) (fractional scientific : Bool) : NumberTag :=
  if fractional || scientific then .float
  else if positive then .unsigned m
  else if wrappingNeg m < 0 then .signed (wrappingNeg m) else .float

def visitByte : NumberTag → Option Nat
  | .unsigned n => if n < 256 then some n else none
  | .signed i => if 0 ≤ i && i.toNat < 256 then some i.toNat else none
  | .float => none

theorem negative_rejected (m : Nat) (f e : Bool) :
    visitByte (numberTag false m f e) = none := by
  by_cases h : wrappingNeg m < 0
  · cases f <;> cases e <;> simp [numberTag,visitByte,h,show ¬ 0 ≤ wrappingNeg m by omega]
  · cases f <;> cases e <;> simp [numberTag,visitByte,h]

theorem positive_visitor (m : Nat) (f e : Bool) :
    visitByte (numberTag true m f e) =
      if f || e || 256 ≤ m then none else some m := by
  by_cases h : m < 256
  · cases f <;> cases e <;> simp [numberTag,visitByte,h,show ¬ 256 ≤ m by omega]
  · cases f <;> cases e <;> simp [numberTag,visitByte,h,show 256 ≤ m by omega]

/-- Project the Rust parse_number/Number/Value/u8 visitor sequence. On an
unsigned significand only the plain-integer branch can reach visit_u64. -/
def integerEnd : Bytes → Bool
  | [] => true
  | b :: _ => (digit b).isNone && b != 46 && b != 101 && b != 69

def finish (n : Nat) (rest : Bytes) : Option (Nat × Bytes) :=
  if integerEnd rest && n < 256 then some (n, rest) else none

theorem finish_visitor (n : Nat) (rest : Bytes) :
    finish n rest =
      if integerEnd rest then (visitByte (numberTag true n false false)).map (·,rest) else none := by
  rw [positive_visitor]
  by_cases bound : n < 256
  · cases tail : integerEnd rest <;> simp [finish,tail,bound,show ¬ 256 ≤ n by omega]
  · cases tail : integerEnd rest <;> simp [finish,tail,bound,show 256 ≤ n by omega]

/-- parse_integer's significand loop. Leaving the u64 range returns F64 or
an error, both of which fail the subsequent u8 conversion. -/
def scan (acc : Nat) : Bytes → Option (Nat × Bytes)
  | [] => finish acc []
  | b :: bs =>
    match digit b with
    | none => finish acc (b :: bs)
    | some n =>
      if overflow acc n (2^64 - 1) then none
      else scan (acc * 10 + n) bs

/-- Includes the explicit leading-zero rejection and all negative branches.
This input begins at the first non-whitespace byte of a scalar token. -/
def readByte : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: bs =>
    match digit b with
    | none => none
    | some n => if n = 0 then finish 0 bs else scan n bs

def candidate (acc : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  let d := digits acc bs
  finish d.value d.rest

theorem digits_ge (acc : Nat) (bs : Bytes) : acc ≤ (digits acc bs).value := by
  induction bs generalizing acc with
  | nil => simp [digits]
  | cons b bs ih =>
    cases h : digit b with
    | none => simp [digits,h]
    | some n =>
      have le := ih (acc * 10 + n)
      simp [digits,h]
      omega

theorem scan_eq (acc : Nat) (bs : Bytes) : scan acc bs = candidate acc bs := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    cases h : digit b with
    | none => simp [scan,candidate,digits,h]
    | some n =>
      by_cases big : overflow acc n (2^64 - 1) = true
      · have bound := (overflow_iff acc n (2^64 - 1) (digit_bound h)).mp big
        have le := digits_ge (acc * 10 + n) bs
        have notSmall : ¬ (digits (acc * 10 + n) bs).value < 256 := by omega
        simp [scan,candidate,digits,h,big,finish,notSmall]
      · simpa [scan,candidate,digits,h,big] using ih (acc * 10 + n)

/-- Every arbitrary byte list has the same u8 projection as unbounded decimal
accumulation with the serde token boundary check. In particular no discarded
overflow digit can turn a rejected value back into a byte. -/
theorem readByte_eq (bs : Bytes) : readByte bs =
    (integerDigits bs >>= fun d => finish d.value d.rest) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    by_cases eq : b = 48
    · subst b; rfl
    · cases h : digit b with
      | none =>
        simp [readByte,h]
        have integer : integerDigits (b :: bs) = none := by
          unfold integerDigits
          split <;> simp_all
        rw [integer]; rfl
      | some n =>
        have nonzero : n ≠ 0 := by
          intro zero; unfold digit at h; split at h <;> simp_all <;> omega
        have integer : integerDigits (b :: bs) =
          some { digits n bs with count := (digits n bs).count + 1 } := by
          unfold integerDigits
          split <;> simp_all
        simp [readByte,h,nonzero,scan_eq,candidate,integer,Bind.bind,Option.bind]

/-- No positive-width floating token can masquerade as a plain integer. -/
theorem numberValue_nat_iff (neg : Bool) (m frac : Nat) (f e : Bool)
    (exp : Int) (n : Nat) :
    numberValue neg m frac f e exp = some (JsonNumber.fromNat n) ↔
      neg = false ∧ m = n ∧ f = false ∧ e = false ∧ m < 2^64 := by
  have floatReject (b : Bool) : floatingNumber b m (exp - (frac : Int)) ≠ ⟨n,0⟩ := by
    intro h
    have pos := floating_exponent b m (exp - (frac : Int))
    rw [h] at pos
    simp at pos
  cases neg <;> cases f <;> cases e <;> simp [numberValue,JsonNumber.fromNat,floatReject]
  all_goals split <;> simp_all [floatReject,JsonNumber.mk.injEq] <;> omega

private theorem fraction_plain {initial : Nat} {xs rest : Bytes} {m count : Nat}
    (h : fraction initial xs = some (m,count,false,rest)) :
    m = initial ∧ count = 0 ∧ rest = xs := by
  unfold fraction at h
  split at h <;> simp_all

private theorem exponent_plain {xs rest : Bytes} {exp : Int}
    (h : exponentPart xs = some (exp,false,rest)) : exp = 0 ∧ rest = xs := by
  unfold exponentPart at h
  split at h
  · dsimp [Bind.bind,Option.bind] at h
    split at h <;> split at h <;> simp_all
  · dsimp [Bind.bind,Option.bind] at h
    split at h <;> split at h <;> simp_all
  · simp_all

private theorem plain_parts (d : Digits) (h : integerEnd d.rest = true) :
    fraction d.value d.rest = some (d.value,0,false,d.rest) ∧
      exponentPart d.rest = some (0,false,d.rest) := by
  rcases d with ⟨value,count,rest⟩
  cases rest with
  | nil => simp [fraction,exponentPart]
  | cons b bs =>
    simp [integerEnd] at h
    constructor
    · unfold fraction; split <;> simp_all
    · unfold exponentPart; split <;> simp_all

private theorem small_finite (d : Digits) (h : integerEnd d.rest = true)
    (small : d.value < 256) : finiteMagnitude (serdeParts d 0).1 (serdeParts d 0).2 = true := by
  have pre : integerPrefix d.count d.value = (d.value,0) := by
    cases d.count <;> simp [integerPrefix,show d.value < 2^64 by omega]
  have frac : (match d.rest with | 46 :: bs => fractionPrefix d.value bs | _ => (d.value,0)) = (d.value,0) := by
    cases rest : d.rest with
    | nil => rfl
    | cons b bs =>
      simp [rest,integerEnd] at h
      split <;> simp_all
  have parts : serdeParts d 0 = (d.value,0) := by
    unfold serdeParts
    rw [pre]
    cases rest : d.rest with
    | nil => simp
    | cons b bs =>
      simp [rest,integerEnd] at h
      split <;> simp_all
  rw [parts]
  have smallLog : d.value.log2 ≤ 52 := by
    by_cases z : d.value = 0
    · simp [z]
    · have : d.value < 2^(52+1) := by omega
      exact Nat.lt_succ_iff.mp ((Nat.log2_lt z).mpr this)
  simp [finiteMagnitude,exact_binary64_integer _ smallLog,show roundedBinary64Nat 1 = 1 from exact_binary64_integer 1 ((Nat.log2_lt (by decide : (1 : Nat) ≠ 0)).mpr (by decide) |> Nat.lt_succ_iff.mp)]
  unfold overflowThreshold
  omega

private def splitSign (bs : Bytes) : Bool × Bytes :=
  match bs with | 45 :: rest => (true,rest) | _ => (false,bs)

private def numberParser (bs : Bytes) : Option (Json × Bytes) := do
  let (neg,xs) := splitSign bs
  let d ← integerDigits xs
  let (m, frac, fractional, rest) ← fraction d.value d.rest
  let (exp, scientific, rest) ← exponentPart rest
  let (sig,shift) := serdeParts d exp
  if !finiteMagnitude sig shift then none else do
    let n ← numberValue neg m frac fractional scientific exp
    return (.num n,rest)

private theorem numberParser_eq (bs : Bytes) : readNumber bs = numberParser bs := rfl

/-- The byte reader and the source-level unsigned projection agree for all
lists, including malformed numeric tokens. The boundary condition is needed
because ByteJson.readNumber is a prefix parser, whereas Rust's special zero
branch rejects a following digit immediately. JSON's enclosing grammar also
rejects that digit. -/
theorem readByte_number (bs rest : Bytes) (n : Nat) :
    readByte bs = some (n,rest) ↔
      readNumber bs = some (.num (JsonNumber.fromNat n),rest) ∧
      n < 256 ∧ integerEnd rest = true := by
  rw [readByte_eq]
  constructor
  · intro h
    cases hd : integerDigits bs with
    | none => simp [hd,Bind.bind,Option.bind] at h
    | some d =>
      simp [hd,Bind.bind,Option.bind,finish] at h
      obtain ⟨⟨bound,small⟩,rfl,rfl⟩ := h
      refine ⟨?_,small,bound⟩
      have parts := plain_parts d bound
      have finite := small_finite d bound small
      have nv := positive_integer_value d.value (by omega)
      have sign : splitSign bs = (false,bs) := by
        unfold splitSign; split <;> simp_all [integerDigits,digit]
      simp [numberParser_eq,numberParser,sign,hd,parts.1,parts.2,Bind.bind,Option.bind,finite,nv]
  · rintro ⟨h,small,bound⟩
    rw [numberParser_eq] at h
    unfold numberParser at h
    generalize hs : splitSign bs = pair at h
    obtain ⟨neg,xs⟩ := pair
    cases hd : integerDigits xs with
    | none => simp [hd,Bind.bind,Option.bind] at h
    | some d =>
      cases hf : fraction d.value d.rest with
      | none => simp [hd,hf,Bind.bind,Option.bind] at h
      | some fp =>
        obtain ⟨m,frac,f,tail⟩ := fp
        cases he : exponentPart tail with
        | none => simp [hd,hf,he,Bind.bind,Option.bind] at h
        | some ep =>
          obtain ⟨exp,e,after⟩ := ep
          by_cases finite : finiteMagnitude (serdeParts d exp).1 (serdeParts d exp).2 = true
          · simp [hd,hf,he,finite,Bind.bind,Option.bind,Pure.pure] at h
            cases hn : numberValue neg m frac f e exp with
            | none => simp [hn] at h
            | some v =>
              simp [hn] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨rfl,rfl,rfl,rfl,_⟩ := (numberValue_nat_iff _ _ _ _ _ _ _).mp hn
              obtain ⟨rfl,rfl,rfl⟩ := fraction_plain hf
              obtain ⟨rfl,rfl⟩ := exponent_plain he
              have eq : bs = xs := by
                unfold splitSign at hs; split at hs <;> simp_all
              subst xs
              simp [hd,Bind.bind,Option.bind,finish,bound,small]
          · simp [hd,hf,he,finite,Bind.bind,Option.bind] at h

theorem getNat_number_iff (j : Json) (n : Nat) :
    j.getNat? = .ok n ↔ j = .num (JsonNumber.fromNat n) := by
  cases j <;> simp [Json.getNat?,JsonNumber.fromNat]
  rename_i number
  obtain ⟨m,exp⟩ := number
  cases exp <;> cases m <;> simp [Json.getNat?,Pure.pure,Except.pure] <;> omega

/-- The source-projected u8 result is exactly the wire's field acceptance for
numeric tokens whenever the enclosing JSON grammar accepts the remainder. -/
theorem readByte_wire (bs rest : Bytes) (n : Nat) (boundary : integerEnd rest = true) :
    readByte bs = some (n,rest) ↔
      ∃ j, readNumber bs = some (j,rest) ∧ Engine.Wire.num j = .ok n := by
  rw [readByte_number]
  constructor
  · rintro ⟨h,small,_⟩
    exact ⟨.num (JsonNumber.fromNat n),h,(RustWire.byte_iff _ _).mpr
      ⟨(getNat_number_iff _ _).mpr rfl,small⟩⟩
  · rintro ⟨j,h,hw⟩
    obtain ⟨hn,small⟩ := (RustWire.byte_iff _ _).mp hw
    exact ⟨(getNat_number_iff _ _).mp hn ▸ h,small,boundary⟩

/-- End-of-input and trailing JSON whitespace always satisfy the lexical
boundary condition required by the enclosing JSON grammar. -/
theorem clean_tail (rest : Bytes) (h : skipSpace rest = []) : integerEnd rest = true := by
  cases rest with
  | nil => rfl
  | cons b bs =>
    have white := (whitespace_empty _).mp h b (by simp)
    simp [whitespace] at white
    rcases white with ((rfl|rfl)|rfl)|rfl <;> rfl

/-- Scalar-token success and value agreement, with leading and trailing
whitespace included. The reader remains total on arbitrary natural byte lists. -/
theorem complete_scalar (bs : Bytes) (n : Nat) :
    (∃ rest, readByte (skipSpace bs) = some (n,rest) ∧ skipSpace rest = []) ↔
    (∃ j rest, readNumber (skipSpace bs) = some (j,rest) ∧
      Engine.Wire.num j = .ok n ∧ skipSpace rest = []) := by
  constructor
  · rintro ⟨rest,h,tail⟩
    obtain ⟨j,hj,hw⟩ := (readByte_wire _ _ _ (clean_tail rest tail)).mp h
    exact ⟨j,rest,hj,hw,tail⟩
  · rintro ⟨j,rest,hj,hw,tail⟩
    exact ⟨rest,(readByte_wire _ _ _ (clean_tail rest tail)).mpr ⟨j,hj,hw⟩,tail⟩

end Truco.SerdeInteger
