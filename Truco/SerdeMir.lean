import TrucoRust
import Truco.ByteJsonProof

/-! A certificate for rustc's MIR of serde_json::read::decode_four_hex_digits.
Only the typed straight-line block shape below is supported. The witness
reprints the whole function, including checked indexing and shift, and
the compiler's two little-endian allocations. We model a failing assertion
separately from the Rust Option::None result. -/
namespace Truco.SerdeMir
open ByteJson
abbrev W := BitVec 32
abbrev Byte := Fin 256
abbrev Memory := Byte → BitVec 16
inductive Addr where | high | low

def Addr.name : Addr → String
  | .high => "alloc533"
  | .low => "alloc17"

structure Image where
  high : Memory
  low : Memory

def Image.load (m : Image) : Addr → Memory
  | .high => m.high
  | .low => m.low

def nibble (b : Byte) := BitVec.ofNat 4 ((hex b.val).getD 0)

def table (shift : Nat) (b : Byte) : BitVec 16 :=
  if (hex b.val).isSome then (nibble b).setWidth 16 <<< (BitVec.ofNat 16 shift)
  else 65535#16

def memory : Image := ⟨table 4, table 0⟩

def digitChar (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
def octet (v : Nat) := String.mk [digitChar (v / 16 % 16), digitChar (v % 16)]
def dumpWord (v : BitVec 16) := octet v.toNat ++ " " ++ octet (v.toNat / 256)

def printable (n : Nat) := if 32 ≤ n ∧ n < 127 then Char.ofNat n else '.'

def dump (m : Memory) : String :=
  String.join ((List.finRange 32).map fun i =>
    "    0x" ++ String.singleton (digitChar (i.val / 16)) ++ octet (i.val * 16) ++ " │ " ++
      String.intercalate " " ((List.finRange 8).map fun j =>
        dumpWord (m ⟨i.val * 8 + j.val, by omega⟩)) ++ " │ " ++
      String.mk ((List.finRange 8).flatMap fun j =>
        let n := (m ⟨i.val * 8 + j.val, by omega⟩).toNat
        [printable (n % 256), printable (n / 256)]) ++ "\n")

inductive Bin where | bitOr | bitAnd | bitXor

def Bin.name : Bin → String
  | .bitOr => "BitOr" | .bitAnd => "BitAnd" | .bitXor => "BitXor"

def Bin.eval : Bin → W → W → W
  | .bitOr => (· ||| ·) | .bitAnd => (· &&& ·) | .bitXor => (· ^^^ ·)

structure Code where
  first : Addr
  second : Addr
  third : Addr
  fourth : Addr
  lhs : Bin
  shift : BitVec 32
  rhs : Bin
  last : Bin

def actual : Code := ⟨.high, .low, .high, .low, .bitOr, 8, .bitOr, .bitOr⟩

/-- Render the complete fixed register layout, keeping both references to
the checked shift operand and all four allocation references in sync. -/
def render (p : Code) (m : Image) : String :=
  "fn decode_four_hex_digits(_1: u8, _2: u8, _3: u8, _4: u8) -> core::option::Option<u16> {\n    debug a => _1;\n    debug b => _2;\n    debug c => _3;\n    debug d => _4;\n    let mut _0: core::option::Option<u16>;\n    let _5: i32;\n    let mut _6: i16;\n    let mut _7: &[i16; 256];\n    let _8: usize;\n    let mut _9: bool;\n    let mut _11: i16;\n    let mut _12: &[i16; 256];\n    let _13: usize;\n    let mut _14: bool;\n    let mut _16: i16;\n    let mut _17: &[i16; 256];\n    let _18: usize;\n    let mut _19: bool;\n    let mut _21: i16;\n    let mut _22: &[i16; 256];\n    let _23: usize;\n    let mut _24: bool;\n    let mut _26: i32;\n    let mut _27: i32;\n    let mut _28: i32;\n    let mut _29: u32;\n    let mut _30: bool;\n    let mut _31: bool;\n    let mut _32: u16;\n    scope 1 {\n        debug a => _5;\n        let _10: i32;\n        scope 2 {\n            debug b => _10;\n            let _15: i32;\n            scope 3 {\n                debug c => _15;\n                let _20: i32;\n                scope 4 {\n                    debug d => _20;\n                    let _25: i32;\n                    scope 5 {\n                        debug codepoint => _25;\n                    }\n                }\n            }\n        }\n    }\n\n    bb0: {\n        _7 = const {" ++
  p.first.name ++
  ": &[i16; 256]};\n        _8 = copy _1 as usize (IntToInt);\n        _9 = Lt(copy _8, const 256_usize);\n        assert(move _9, \"index out of bounds: the length is {} but the index is {}\", const 256_usize, copy _8) -> [success: bb1, unwind continue];\n    }\n\n    bb1: {\n        _6 = copy (*_7)[_8];\n        _5 = move _6 as i32 (IntToInt);\n        _12 = const {" ++
  p.second.name ++
  ": &[i16; 256]};\n        _13 = copy _2 as usize (IntToInt);\n        _14 = Lt(copy _13, const 256_usize);\n        assert(move _14, \"index out of bounds: the length is {} but the index is {}\", const 256_usize, copy _13) -> [success: bb2, unwind continue];\n    }\n\n    bb2: {\n        _11 = copy (*_12)[_13];\n        _10 = move _11 as i32 (IntToInt);\n        _17 = const {" ++
  p.third.name ++
  ": &[i16; 256]};\n        _18 = copy _3 as usize (IntToInt);\n        _19 = Lt(copy _18, const 256_usize);\n        assert(move _19, \"index out of bounds: the length is {} but the index is {}\", const 256_usize, copy _18) -> [success: bb3, unwind continue];\n    }\n\n    bb3: {\n        _16 = copy (*_17)[_18];\n        _15 = move _16 as i32 (IntToInt);\n        _22 = const {" ++
  p.fourth.name ++
  ": &[i16; 256]};\n        _23 = copy _4 as usize (IntToInt);\n        _24 = Lt(copy _23, const 256_usize);\n        assert(move _24, \"index out of bounds: the length is {} but the index is {}\", const 256_usize, copy _23) -> [success: bb4, unwind continue];\n    }\n\n    bb4: {\n        _21 = copy (*_22)[_23];\n        _20 = move _21 as i32 (IntToInt);\n        _28 = " ++
  p.lhs.name ++
  "(copy _5, copy _10);\n        _29 = const " ++
  toString p.shift.toNat ++
  "_i32 as u32 (IntToInt);\n        _30 = Lt(move _29, const 32_u32);\n        assert(move _30, \"attempt to shift left by `{}`, which would overflow\", const " ++
  toString p.shift.toNat ++
  "_i32) -> [success: bb5, unwind continue];\n    }\n\n    bb5: {\n        _27 = Shl(move _28, const " ++
  toString p.shift.toNat ++
  "_i32);\n        _26 = " ++
  p.rhs.name ++
  "(move _27, copy _15);\n        _25 = " ++
  p.last.name ++
  "(move _26, copy _20);\n        _31 = Ge(copy _25, const 0_i32);\n        switchInt(move _31) -> [0: bb7, otherwise: bb6];\n    }\n\n    bb6: {\n        _32 = copy _25 as u16 (IntToInt);\n        _0 = core::option::Option::<u16>::Some(move _32);\n        goto -> bb8;\n    }\n\n    bb7: {\n        _0 = core::option::Option::<u16>::None;\n        goto -> bb8;\n    }\n\n    bb8: {\n        return;\n    }\n}\n\n" ++
  Addr.high.name ++
  " (static: HEX1, size: 512, align: 2) {\n" ++
  dump m.high ++
  "}\n\n" ++
  Addr.low.name ++
  " (static: HEX0, size: 512, align: 2) {\n" ++
  dump m.low ++
  "}\n"

def source := include_str "../.lake/hex.mir"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem image_checked : source = render actual memory := by rfl

/-- Finite input types discharge MIR's four bounds checks. The remaining
assertion checks a u32 shift count before Shl. The final comparison is signed. -/
def execute (p : Code) (m : Image) (a b c d : Byte) : Option (Option Nat) :=
  let load := fun addr i => (m.load addr i).signExtend 32
  let x := p.lhs.eval (load p.first a) (load p.second b)
  if p.shift.toNat < 32 then
    let y := p.rhs.eval (x <<< p.shift) (load p.third c)
    let z := p.last.eval y (load p.fourth d)
    some (if (0#32).sle z then some (z.setWidth 16).toNat else none)
  else none

def tab (b : BitVec 4) (ok : Bool) (shift : Nat) : W :=
  (if ok then b.setWidth 16 <<< (BitVec.ofNat 16 shift) else (65535#16)).signExtend 32
def comb (a b c d : W) : W := ((a ||| b) <<< (8#32)) ||| c ||| d

theorem tab_bits : ∀ (a : BitVec 4) (p : Bool),
    (tab a p 4).getLsbD 23 = !p ∧ (tab a p 0).getLsbD 23 = !p ∧
    (tab a p 4).msb = !p ∧ (tab a p 0).msb = !p := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem combine_pair : ∀ (a b : BitVec 4),
    (tab a true 4 ||| tab b true 0).toNat = a.toNat * 16 + b.toNat := by decide

theorem pack (a b c d : BitVec 4) (p q r s : Bool) :
    let x := comb (tab a p 4) (tab b q 0) (tab c r 4) (tab d s 0)
    (0#32).sle x = (p && q && r && s) ∧
    ((p && q && r && s) = true → (x.setWidth 16).toNat =
       a.toNat * 4096 + b.toNat * 256 + c.toNat * 16 + d.toNat) := by
  constructor
  · have sign (x : W) : (0#32).sle x = !x.msb := by
      by_cases neg : x.toInt < 0
      · simp [BitVec.sle_eq_decide,BitVec.msb_eq_toInt,neg,(by omega : ¬0 ≤ x.toInt)]
      · simp [BitVec.sle_eq_decide,BitVec.msb_eq_toInt,neg,(by omega : 0 ≤ x.toInt)]
    rw [sign]
    simp only [comb, BitVec.msb_or, (tab_bits c r).2.2.1, (tab_bits d s).2.2.2]
    rw [BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_shiftLeft',BitVec.getLsbD_or]
    change (!((true && true && ((tab a p 4).getLsbD 23 || (tab b q 0).getLsbD 23) || !r) || !s)) = _
    rw [(tab_bits a p).1,(tab_bits b q).2.1]
    cases p <;> cases q <;> cases r <;> cases s <;> rfl
  · intro ok
    simp only [Bool.and_eq_true] at ok
    rcases ok with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hd := d.isLt
    rw [comb,BitVec.or_assoc,BitVec.toNat_setWidth,BitVec.toNat_or,BitVec.shiftLeft_eq',
        BitVec.toNat_shiftLeft,combine_pair,combine_pair,Nat.shiftLeft_eq]
    change (((a.toNat * 16 + b.toNat) * 256 % 4294967296 ||| (c.toNat * 16 + d.toNat)) % 65536) = _
    have small : c.toNat * 16 + d.toNat < 2^8 := by omega
    rw [Nat.mod_eq_of_lt (by omega : (a.toNat * 16 + b.toNat) * 256 < 4294967296),
        Nat.mul_comm _ 256, ← Nat.two_pow_add_eq_or_of_lt small]
    omega

theorem nibble_eq (b : Byte) (x : Nat) (e : hex b.val = some x) : (nibble b).toNat = x := by
  simp only [nibble, e, Option.getD_some, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (hex_bound e)

def packed (a b c d : Byte) :=
  comb (tab (nibble a) (hex a.val).isSome 4) (tab (nibble b) (hex b.val).isSome 0)
    (tab (nibble c) (hex c.val).isSome 4) (tab (nibble d) (hex d.val).isSome 0)

theorem decode (a b c d : Byte) (rest : Bytes) :
    (execute actual memory a b c d).map (Option.map (fun n => (n,rest))) =
      some (hex4 (a.val :: b.val :: c.val :: d.val :: rest)) := by
  have fact := pack (nibble a) (nibble b) (nibble c) (nibble d)
    (hex a.val).isSome (hex b.val).isSome (hex c.val).isSome (hex d.val).isSome
  change Option.map _ (some (if (0#32).sle (packed a b c d) then
    some ((packed a b c d).setWidth 16).toNat else none)) = _
  rw [show (0#32).sle (packed a b c d) = _ from fact.1]
  by_cases ok : ((hex a.val).isSome && (hex b.val).isSome &&
      (hex c.val).isSome && (hex d.val).isSome) = true
  · rw [if_pos ok, show ((packed a b c d).setWidth 16).toNat = _ from fact.2 ok]
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at ok
    rcases ok with ⟨⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,⟨z,hz⟩⟩,⟨w,hw⟩⟩
    rw [nibble_eq a x hx, nibble_eq b y hy, nibble_eq c z hz, nibble_eq d w hw]
    simp [hex4,hx,hy,hz,hw]
  · rw [if_neg ok]
    cases ha : hex a.val <;> cases hb : hex b.val <;> cases hc : hex c.val <;>
      cases hd : hex d.val <;> simp [ha,hb,hc,hd,hex4] at ok ⊢

end Truco.SerdeMir
