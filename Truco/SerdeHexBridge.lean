import Truco.SerdeMir
import Truco.SerdeScan

namespace Truco.SerdeHexBridge
open ByteJson SerdeMir SerdeScan

def sliceHexSource := "    fn decode_hex_escape(&mut self) -> Result<u16> {\n        match self.slice[self.index..] {\n            [a, b, c, d, ..] => {\n                self.index += 4;\n                match decode_four_hex_digits(a, b, c, d) {\n                    Some(val) => Ok(val),\n                    None => error(self, ErrorCode::InvalidEscape),\n                }\n            }\n            _ => {\n                self.index = self.slice.len();\n                error(self, ErrorCode::EofWhileParsingString)\n            }\n        }\n    }\n"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem slice_checked : hasAt readSource 20610 sliceHexSource = true := by decide

/-- ByteJson uses lists of naturals. Extend the u8 implementation to that
domain by mapping nonbytes to NUL, which also fails hex conversion. -/
def byte (n : Nat) : SerdeMir.Byte := if h : n < 256 then ⟨n,h⟩ else 0

theorem hex_byte (n : Nat) : hex (byte n).val = hex n := by
  by_cases h : n < 256
  · simp [byte,h]
  · have e : hex n = none := by
      have a : ¬ n ≤ 57 := by omega
      have b : ¬ n ≤ 70 := by omega
      have c : ¬ n ≤ 102 := by omega
      simp [hex,a,b,c]
    rw [e,byte,dif_neg h]
    rfl

/-- The outer option denotes MIR assertion failure. A short input is a
normal JSON error, as is any input containing a nonhexadecimal byte. -/
def readHex : Bytes → Option (Option (Nat × Bytes))
  | a :: b :: c :: d :: rest =>
    (execute actual memory (byte a) (byte b) (byte c) (byte d)).map
      (Option.map (fun n => (n,rest)))
  | _ => some none

theorem readHex_eq (bs : Bytes) : readHex bs = some (hex4 bs) := by
  match bs with
  | a :: b :: c :: d :: rest =>
    rw [readHex, decode]
    simp only [hex4, hex_byte]
  | [] | [_] | [_,_] | [_,_,_] => rfl

def unicode := rustUnicode (fun xs => (readHex xs).join)

theorem unicode_eq (bs : Bytes) : unicode bs = unicodeEscape bs := by
  unfold unicode
  simp only [readHex_eq, Option.join]
  exact rustUnicode_eq bs

def parseEscape : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: bs =>
    match escapeProgram.find? (fun arm => arm.1 == b) with
    | some arm => some (arm.2, bs)
    | none => if b = 117 then unicode bs else none

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem parseEscape_eq (bs : Bytes) : parseEscape bs = escape bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [parseEscape, unicode_eq]
    -- Successive constructor cases cover all byte literals in the Rust
    -- match. Every value above the largest tag takes its wildcard arm.
    iterate 118
      cases b
      · rfl
      rename_i b
    rfl

end Truco.SerdeHexBridge
