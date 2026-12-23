import TrucoRust
import Truco.ByteJson

/-! Restricted, source-witnessed semantics for the slice reader, JSON
whitespace loop, identifier and escape handling in serde_json 1.0.157.
Unicode interpretation is parameterized by a hexadecimal decoder. -/
namespace Truco.SerdeScan
open ByteJson Lean

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

def deSource : String := include_str "../.lake/serde_json/src/de.rs"
def readSource : String := include_str "../.lake/serde_json/src/read.rs"

/-- The source offset is checked by the kernel against the full included file.
The position is a character offset into the locked source, not a trusted
source excerpt. -/
def hasAt (source : String) (offset : Nat) (fragment : String) : Bool :=
  fragment.toList.isPrefixOf (source.toList.drop offset)

structure WhiteLoop where
  bytes : List Nat
  deriving Repr

def rustByteLiteral : Nat → String
  | 8 => "b'\\x08'"
  | 12 => "b'\\x0c'"
  | 9 => "b'\\t'"
  | 10 => "b'\\n'"
  | 13 => "b'\\r'"
  | 92 => "b'\\\\'"
  | n => "b'" ++ String.singleton (Char.ofNat n) ++ "'"

def renderWhite (loop : WhiteLoop) : String :=
  "    pub(crate) fn parse_whitespace(&mut self) -> Result<Option<u8>> {\n        loop {\n            match tri!(self.peek()) {\n                Some(" ++
  String.intercalate " | " (loop.bytes.map rustByteLiteral) ++
  ") => {\n                    self.eat_char();\n                }\n                other => {\n                    return Ok(other);\n                }\n            }\n        }\n    }"

def whitespaceProgram : WhiteLoop := ⟨[32,10,9,13]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedWhitespace : hasAt deSource 8201 (renderWhite whitespaceProgram) = true := by decide

/-- The source slice reader returns the indexed byte, advances the cursor
only on consumption, and reports end of input once the cursor reaches length. -/
def sliceReaderSource : String :=
  "impl<'a> Read<'a> for SliceRead<'a> {\n    #[inline]\n    fn next(&mut self) -> Result<Option<u8>> {\n        // `Ok(self.slice.get(self.index).map(|ch| { self.index += 1; *ch }))`\n        // is about 10% slower.\n        Ok(if self.index < self.slice.len() {\n            let ch = self.slice[self.index];\n            self.index += 1;\n            Some(ch)\n        } else {\n            None\n        })\n    }\n\n    #[inline]\n    fn peek(&mut self) -> Result<Option<u8>> {\n        // `Ok(self.slice.get(self.index).map(|ch| *ch))` is about 10% slower\n        // for some reason.\n        Ok(if self.index < self.slice.len() {\n            Some(self.slice[self.index])\n        } else {\n            None\n        })\n    }\n\n    #[inline]\n    fn discard(&mut self) {\n        self.index += 1;\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedReader : hasAt readSource 18386 sliceReaderSource = true := by decide

/-- The matching cursor semantics of the supported reader idioms uses the
remaining suffix as its state. `peek` returns the first byte and `discard`
drops one byte. These operations have no I/O error for an in-memory slice. -/
def runWhite (loop : WhiteLoop) : Bytes → Bytes
  | [] => []
  | b :: bs => if loop.bytes.contains b then runWhite loop bs else b :: bs

theorem whitespaceByte (b : Nat) : whitespaceProgram.bytes.contains b = whitespace b := by
  simp [whitespaceProgram, ByteJson.whitespace, Bool.or_assoc, Bool.or_left_comm]
  ac_rfl

theorem runWhite_eq (bs : Bytes) : runWhite whitespaceProgram bs = skipSpace bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [runWhite, skipSpace, whitespaceByte, ih]

/-- Ident scanning models the Rust for-loop: consume one byte for each
expected byte, accepting only exact equality and failing on EOF. -/
def consumeIdent : Bytes → Bytes → Option Bytes
  | [], bs => some bs
  | _, [] => none
  | a :: as, b :: bs => if a = b then consumeIdent as bs else none

def identSource : String :=
  "    fn parse_ident(&mut self, ident: &[u8]) -> Result<()> {\n        for expected in ident {\n            match tri!(self.next_char()) {\n                None => {\n                    return Err(self.error(ErrorCode::EofWhileParsingValue));\n                }\n                Some(next) => {\n                    if next != *expected {\n                        return Err(self.error(ErrorCode::ExpectedSomeIdent));\n                    }\n                }\n            }\n        }\n\n        Ok(())\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedIdent : hasAt deSource 14119 identSource = true := by decide

theorem consumeIdent_iff (ident bytes rest : Bytes) :
    consumeIdent ident bytes = some rest ↔ bytes = ident ++ rest := by
  induction ident generalizing bytes with
  | nil => simp [consumeIdent, eq_comm]
  | cons a as ih =>
    cases bytes with
    | nil => simp [consumeIdent]
    | cons b bs => by_cases h : a = b <;> simp [consumeIdent,h,ih,eq_comm]

/-- The byte operands in every ordinary escape arm determine both the
rendered Rust arm and the source interpretation. The Unicode call is left
as a separate grammar operation. -/
def escapeProgram : List (Nat × Nat) :=
  [(34,34),(92,92),(47,47),(98,8),(102,12),(110,10),(114,13),(116,9)]

def renderEscape (arms : List (Nat × Nat)) (unicodeByte : Nat) : String :=
  "fn parse_escape<'de, R: Read<'de>>(\n    read: &mut R,\n    validate: bool,\n    scratch: &mut Vec<u8>,\n) -> Result<()> {\n    let ch = tri!(next_or_eof(read));\n\n    match ch {\n" ++
  String.join (arms.map fun (b,n) => "        " ++ rustByteLiteral b ++ " => scratch.push(" ++ rustByteLiteral n ++ "),\n") ++
  "        " ++ rustByteLiteral unicodeByte ++ " => return parse_unicode_escape(read, validate, scratch),\n        _ => return error(read, ErrorCode::InvalidEscape),\n    }\n\n    Ok(())\n}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedEscape : hasAt readSource 29157 (renderEscape escapeProgram 117) = true := by decide

/-- Source match semantics for parse_escape. The Unicode call denotes the
UTF-8-validating grammar operation; scratch stores the UTF-8 codepoint. -/
def escapeMatch : Bytes → Option (Nat × Bytes)
  | 34 :: bs => some (34,bs)
  | 92 :: bs => some (92,bs)
  | 47 :: bs => some (47,bs)
  | 98 :: bs => some (8,bs)
  | 102 :: bs => some (12,bs)
  | 110 :: bs => some (10,bs)
  | 114 :: bs => some (13,bs)
  | 116 :: bs => some (9,bs)
  | 117 :: bs => unicodeEscape bs
  | _ => none

theorem escapeMatch_eq : escapeMatch = escape := rfl

/-- Each parsed ordinary arm of the rendered source agrees with the
operational matcher for all tails. -/
theorem escapeArms_eq (rest : Bytes) :
    ∀ arm ∈ escapeProgram, escapeMatch (arm.1 :: rest) = some (arm.2,rest) := by
  intro arm mem
  simp [escapeProgram] at mem
  rcases mem with h|h|h|h|h|h|h|h <;> rw [h] <;> rfl

/-- Exact witness for the Unicode procedure, including the unused
`validate = false` branches, which are outside the UTF-8 string model. -/
def unicodeSource : String := "fn parse_unicode_escape<'de, R: Read<'de>>(\n    read: &mut R,\n    validate: bool,\n    scratch: &mut Vec<u8>,\n) -> Result<()> {\n    let mut n = tri!(read.decode_hex_escape());\n\n    // Non-BMP characters are encoded as a sequence of two hex escapes,\n    // representing UTF-16 surrogates. If deserializing a utf-8 string the\n    // surrogates are required to be paired, whereas deserializing a byte string\n    // accepts lone surrogates.\n    if validate && n >= 0xDC00 && n <= 0xDFFF {\n        // XXX: This is actually a trailing surrogate.\n        return error(read, ErrorCode::LoneLeadingSurrogateInHexEscape);\n    }\n\n    loop {\n        if n < 0xD800 || n > 0xDBFF {\n            // Every u16 outside of the surrogate ranges is guaranteed to be a\n            // legal char.\n            push_wtf8_codepoint(n as u32, scratch);\n            return Ok(());\n        }\n\n        // n is a leading surrogate, we now expect a trailing surrogate.\n        let n1 = n;\n\n        if tri!(peek_or_eof(read)) == b'\\\\' {\n            read.discard();\n        } else {\n            return if validate {\n                read.discard();\n                error(read, ErrorCode::UnexpectedEndOfHexEscape)\n            } else {\n                push_wtf8_codepoint(n1 as u32, scratch);\n                Ok(())\n            };\n        }\n\n        if tri!(peek_or_eof(read)) == b'u' {\n            read.discard();\n        } else {\n            return if validate {\n                read.discard();\n                error(read, ErrorCode::UnexpectedEndOfHexEscape)\n            } else {\n                push_wtf8_codepoint(n1 as u32, scratch);\n                // The \\ prior to this byte started an escape sequence, so we\n                // need to parse that now. This recursive call does not blow the\n                // stack on malicious input because the escape is not \\u, so it\n                // will be handled by one of the easy nonrecursive cases.\n                parse_escape(read, validate, scratch)\n            };\n        }\n\n        let n2 = tri!(read.decode_hex_escape());\n\n        if n2 < 0xDC00 || n2 > 0xDFFF {\n            if validate {\n                return error(read, ErrorCode::LoneLeadingSurrogateInHexEscape);\n            }\n            push_wtf8_codepoint(n1 as u32, scratch);\n            // If n2 is a leading surrogate, we need to restart.\n            n = n2;\n            continue;\n        }\n\n        // This value is in range U+10000..=U+10FFFF, which is always a valid\n        // codepoint.\n        let n = ((((n1 - 0xD800) as u32) << 10) | (n2 - 0xDC00) as u32) + 0x1_0000;\n        push_wtf8_codepoint(n, scratch);\n        return Ok(());\n    }\n}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedUnicode : hasAt readSource 29891 unicodeSource = true := by decide

/-- For a validating string, the source loop cannot repeat: every branch
returns, including a nontrailing second surrogate. The source's shift and
OR combine fields whose bits are disjoint. -/
def rustUnicode (decodeHex : Bytes → Option (Nat × Bytes)) (bs : Bytes) : Option (Nat × Bytes) := do
  let (n, rest) ← decodeHex bs
  if 0xdc00 ≤ n && n ≤ 0xdfff then none
  else if n < 0xd800 || 0xdbff < n then some (n,rest)
  else
    match rest with
    | 92 :: 117 :: tail => do
      let (m, after) ← decodeHex tail
      if m < 0xdc00 || 0xdfff < m then none
      else return ((((n - 0xd800) <<< 10) ||| (m - 0xdc00)) + 0x10000, after)
    | _ => none

theorem surrogate_combine (n m : Nat) (h : 0xdc00 ≤ m ∧ m ≤ 0xdfff) :
    (((n - 0xd800) <<< 10) ||| (m - 0xdc00)) + 0x10000 =
    0x10000 + (n - 0xd800) * 1024 + (m - 0xdc00) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm (n - 0xd800), ← Nat.two_pow_add_eq_or_of_lt]
  · simp only [Nat.reducePow]
    omega
  · omega

theorem rustUnicode_eq (bs : Bytes) : rustUnicode hex4 bs = unicodeEscape bs := by
  unfold rustUnicode unicodeEscape
  cases e : hex4 bs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨n,rest⟩
    simp only [e, Bind.bind, Option.bind]
    by_cases lo : 0xdc00 ≤ n ∧ n ≤ 0xdfff
    · have nh : ¬(0xd800 ≤ n ∧ n ≤ 0xdbff) := by omega
      simp [lo, nh]
    · by_cases hi : 0xd800 ≤ n ∧ n ≤ 0xdbff
      · have out : ¬(n < 0xd800 ∨ 0xdbff < n) := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, lo, hi.1, hi.2, out, if_false, if_true, and_self]
        split
        · rename_i tail
          cases second : hex4 tail with
          | none => simp [second]
          | some pair =>
            rcases pair with ⟨m,after⟩
            simp only [second, Bind.bind, Option.bind]
            by_cases low : 0xdc00 ≤ m ∧ m ≤ 0xdfff
            · have nout : ¬(m < 0xdc00 ∨ 0xdfff < m) := by omega
              simp [low, nout, surrogate_combine n m low]
            · have bad : m < 0xdc00 ∨ 0xdfff < m := by omega
              simp [low, bad]
        · split <;> simp_all
      · have out : n < 0xd800 ∨ 0xdbff < n := by omega
        simp [lo, hi, out]

end Truco.SerdeScan
