import Lean.Data.Json
import Init.Data.String.Extra

/-! A byte-level, total JSON reader for the wire protocol. Structural fuel is
linear in the byte count and nesting is bounded by the serde_json default.
Floating lexical forms (including negative zero) retain a nonzero decimal
exponent so integer-only wire fields cannot consume them as unsigned bytes.
Objects follow serde_json::Value's last-member-wins rule. -/
namespace Truco.ByteJson
open Lean

abbrev Bytes := List Nat

def whitespace (b : Nat) : Bool := b == 32 || b == 9 || b == 10 || b == 13

def skipSpace : Bytes → Bytes
  | [] => []
  | b :: bs => if whitespace b then skipSpace bs else b :: bs

def digit (b : Nat) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48) else none

def hex (b : Nat) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else none

def hex4 : Bytes → Option (Nat × Bytes)
  | a :: b :: c :: d :: rest => do
    let a ← hex a
    let b ← hex b
    let c ← hex c
    let d ← hex d
    return (a * 4096 + b * 256 + c * 16 + d, rest)
  | _ => none

/-- The only escaped surrogate accepted by JSON strings is a complete pair. -/
def unicodeEscape (bs : Bytes) : Option (Nat × Bytes) := do
  let (n, rest) ← hex4 bs
  if 0xd800 ≤ n && n ≤ 0xdbff then
    match rest with
    | 92 :: 117 :: tail => do
      let (m, after) ← hex4 tail
      if 0xdc00 ≤ m && m ≤ 0xdfff then
        return (0x10000 + (n - 0xd800) * 1024 + (m - 0xdc00), after)
      else none
    | _ => none
  else if 0xdc00 ≤ n && n ≤ 0xdfff then none
  else some (n, rest)

def escape : Bytes → Option (Nat × Bytes)
  | 34 :: bs => some (34, bs)
  | 92 :: bs => some (92, bs)
  | 47 :: bs => some (47, bs)
  | 98 :: bs => some (8, bs)
  | 102 :: bs => some (12, bs)
  | 110 :: bs => some (10, bs)
  | 114 :: bs => some (13, bs)
  | 116 :: bs => some (9, bs)
  | 117 :: bs => unicodeEscape bs
  | _ => none

private def codeBytes (n : Nat) : List UInt8 :=
  String.utf8EncodeChar (Char.ofNat n)

/-- Accumulate bytes backwards; escaped scalars are encoded as UTF-8. -/
def stringLoop : Nat → Bytes → List UInt8 → Option (String × Bytes)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, b :: bs, acc =>
    if b = 34 then
      (String.fromUTF8? acc.reverse.toByteArray).map fun s => (s, bs)
    else if b = 92 then do
      let (n, rest) ← escape bs
      stringLoop fuel rest ((codeBytes n).reverse ++ acc)
    else if b < 32 then none
    else stringLoop fuel bs (UInt8.ofNat b :: acc)

def readString (bs : Bytes) : Option (String × Bytes) :=
  stringLoop (bs.length + 1) bs []

structure Digits where
  value : Nat
  count : Nat
  rest : Bytes

/-- Decimal accumulation includes any supplied prefix, so a fraction does
not require an intermediate, potentially huge power of ten. -/
def digits (initial : Nat) : Bytes → Digits
  | [] => ⟨initial,0,[]⟩
  | b :: bs =>
    match digit b with
    | none => ⟨initial,0,b :: bs⟩
    | some n =>
      let d := digits (initial * 10 + n) bs
      { d with count := d.count + 1 }

def integerDigits : Bytes → Option Digits
  | 48 :: bs => some ⟨0,1,bs⟩
  | b :: bs =>
    match digit b with
    | some n =>
      if n = 0 then none else
        let d := digits n bs
        some { d with count := d.count + 1 }
    | none => none
  | [] => none

def fraction (initial : Nat) : Bytes → Option (Nat × Nat × Bool × Bytes)
  | 46 :: bs =>
    let d := digits initial bs
    if d.count = 0 then none else some (d.value,d.count,true,d.rest)
  | bs => some (initial,0,false,bs)

def exponentDigits (neg : Bool) (bs : Bytes) : Option (Int × Bytes) :=
  let d := digits 0 bs
  if d.count = 0 then none
  else some ((if neg then -(d.value : Int) else d.value), d.rest)

def exponentPart (bs : Bytes) : Option (Int × Bool × Bytes) :=
  let read (xs : Bytes) := do
    let (n, rest) ← match xs with
      | 43 :: tail => exponentDigits false tail
      | 45 :: tail => exponentDigits true tail
      | _ => exponentDigits false xs
    return (n,true,rest)
  match bs with
  | 69 :: rest => read rest
  | 101 :: rest => read rest
  | _ => some (0,false,bs)

/-- Keep the longest integer prefix fitting serde_json's u64 significand.
Each omitted integer digit increases the decimal exponent by one. -/
def integerPrefix : Nat → Nat → Nat × Nat
  | 0, n => (n,0)
  | fuel + 1, n =>
    if n < 2^64 then (n,0) else
      let (sig, omitted) := integerPrefix fuel (n / 10)
      (sig,omitted + 1)

/-- The default serde_json decimal parser ignores the remaining fraction
once appending another digit would overflow the u64 significand. -/
def fractionPrefix (sig : Nat) : Bytes → Nat × Nat
  | [] => (sig,0)
  | b :: bs =>
    match digit b with
    | none => (sig,0)
    | some n =>
      if 2^64 ≤ sig * 10 + n then (sig,0) else
        let (next, included) := fractionPrefix (sig * 10 + n) bs
        (next,included + 1)

def serdeParts (d : Digits) (exp : Int) : Nat × Int :=
  let (sig, omitted) := integerPrefix d.count d.value
  let (sig, included) := match d.rest with
    | 46 :: bs => fractionPrefix sig bs
    | _ => (sig,0)
  (sig,exp + (omitted : Int) - included)

/-- Round a nonnegative integer to binary64 precision, ties to even. For
both operands used by the Rust positive-exponent float path (a u64 and
10^e for e ≤ 308), the rounded value is finite and still an integer. -/
def roundedBinary64Nat (n : Nat) : Nat :=
  let divisor := 2^(n.log2 - 52)
  let whole := n / divisor
  let rem := n % divisor
  let up := divisor < 2 * rem || (divisor == 2 * rem && whole % 2 == 1)
  (whole + if up then 1 else 0) * divisor

/-- Exact midpoint between the largest finite binary64 and overflow. -/
def overflowThreshold : Nat := 2^1024 - 2^970

/-- Finite-result guard of serde_json's default (non-float_roundtrip)
significand/power-table algorithm. Negative exponents only divide and
cannot overflow. The positive power table is bounded at 10^308. -/
def finiteMagnitude (sig : Nat) (shift : Int) : Bool :=
  if sig = 0 || shift < 0 then true
  else if 308 < shift then false
  else roundedBinary64Nat sig * roundedBinary64Nat (10^shift.toNat) < overflowThreshold

/-- A nonzero exponent marks a lexical floating-point token even when its
value is an exact integer. Extremely tiny finite values round to zero. -/
def floatingNumber (neg : Bool) (m : Nat) (shift : Int) : JsonNumber :=
  let signed (n : Nat) : Int := if neg then -(n : Int) else n
  if m = 0 || (toString m).length + shift < -324 then ⟨0,1⟩
  else if shift ≥ 0 then ⟨signed (m * 10^(shift.toNat + 1)),1⟩
  else ⟨signed m,shift.natAbs⟩

/-- JSON integers are unsigned/signed binary64-independent until the native
integer ranges are exceeded. serde_json stores larger finite values as
floats; unsigned wire-byte fields reject them regardless. -/
def numberValue (neg : Bool) (m frac : Nat) (fractional scientific : Bool) (exp : Int) :
    Option JsonNumber :=
  let shift := exp - (frac : Int)
  if fractional || scientific || (neg && m = 0) ||
    (if neg then 2^63 < m else 2^64 ≤ m) then
    some (floatingNumber neg m shift)
  else some ⟨if neg then -(m : Int) else m,0⟩

def readNumber (bs : Bytes) : Option (Json × Bytes) := do
  let (neg, xs) := match bs with
    | 45 :: rest => (true,rest)
    | _ => (false,bs)
  let d ← integerDigits xs
  let (m, frac, fractional, rest) ← fraction d.value d.rest
  let (exp, scientific, rest) ← exponentPart rest
  let (sig, shift) := serdeParts d exp
  if !finiteMagnitude sig shift then none else do
    let n ← numberValue neg m frac fractional scientific exp
    return (.num n,rest)

mutual
  def readValue : Nat → Nat → Bytes → Option (Json × Bytes)
    | 0, _, _ => none
    | fuel + 1, depth, bs =>
      match skipSpace bs with
      | 110 :: 117 :: 108 :: 108 :: rest => some (.null,rest)
      | 116 :: 114 :: 117 :: 101 :: rest => some (.bool true,rest)
      | 102 :: 97 :: 108 :: 115 :: 101 :: rest => some (.bool false,rest)
      | 34 :: rest => (readString rest).map fun (s,tail) => (.str s,tail)
      | 91 :: rest =>
        if depth = 0 then none else
        match skipSpace rest with
        | 93 :: tail => some (.arr #[],tail)
        | tail => readArray fuel (depth - 1) tail []
      | 123 :: rest =>
        if depth = 0 then none else
        match skipSpace rest with
        | 125 :: tail => some (Json.mkObj [],tail)
        | tail => readObject fuel (depth - 1) tail []
      | rest => readNumber rest

  def readArray : Nat → Nat → Bytes → List Json → Option (Json × Bytes)
    | 0, _, _, _ => none
    | fuel + 1, depth, bs, acc => do
      let (v, rest) ← readValue fuel depth bs
      match skipSpace rest with
      | 93 :: tail => some (.arr (v :: acc).reverse.toArray,tail)
      | 44 :: tail => readArray fuel depth tail (v :: acc)
      | _ => none

  def readObject : Nat → Nat → Bytes → List (String × Json) → Option (Json × Bytes)
    | 0, _, _, _ => none
    | fuel + 1, depth, bs, acc =>
      match skipSpace bs with
      | 34 :: rest => do
        let (key, rest) ← readString rest
        match skipSpace rest with
        | 58 :: tail => do
          let (v, rest) ← readValue fuel depth tail
          match skipSpace rest with
          | 125 :: after => some (Json.mkObj ((key,v) :: acc).reverse,after)
          | 44 :: after => readObject fuel depth after ((key,v) :: acc)
          | _ => none
        | _ => none
      | _ => none
end

/-- Parse exactly one JSON value from validated UTF-8 bytes. Any trailing
non-whitespace is an error. -/
def parse (bs : ByteArray) : Option Json := do
  if !String.validateUTF8 bs then none else
  let bytes := bs.toList.map UInt8.toNat
  let (value, rest) ← readValue (4 * bytes.length + 1) 127 bytes
  if (skipSpace rest).isEmpty then some value else none

end Truco.ByteJson
