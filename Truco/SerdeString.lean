import Truco.SerdeHexBridge
import Truco.ByteJsonProof

/-! Source-linked UTF-8 string reading for serde_json's SliceRead validate=true
path. The scratch model copies raw bytes in order, which is the scalar form
of copying maximal ordinary runs and borrowing the unescaped slice. -/
namespace Truco.SerdeString
open ByteJson Lean

/-- The writes in push_wtf8_codepoint, including the shared low byte. -/
def encode (v : UInt32) : List UInt8 :=
  if v ≤ 0x7f then [v.toUInt8]
  else if v ≤ 0x7ff then
    [(v >>> 6).toUInt8 &&& 0x1f ||| 0xc0, v.toUInt8 &&& 0x3f ||| 0x80]
  else if v ≤ 0xffff then
    [(v >>> 12).toUInt8 &&& 0x0f ||| 0xe0, (v >>> 6).toUInt8 &&& 0x3f ||| 0x80,
      v.toUInt8 &&& 0x3f ||| 0x80]
  else
    [(v >>> 18).toUInt8 &&& 0x07 ||| 0xf0, (v >>> 12).toUInt8 &&& 0x3f ||| 0x80,
      (v >>> 6).toUInt8 &&& 0x3f ||| 0x80, v.toUInt8 &&& 0x3f ||| 0x80]

theorem encode_eq (c : Char) : encode c.val = String.utf8EncodeChar c := rfl

/-- All successful escapes in the validating path supply a legal Unicode
scalar, whether the arm is a single escaped ASCII byte or a hex escape. -/
theorem escape_scalar {bs rest : Bytes} {v : Nat}
    (h : SerdeHexBridge.parseEscape bs = some (v,rest)) : Char.isValidCharNat v := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    change (match SerdeScan.escapeProgram.find? (fun arm => arm.1 == b) with
      | some arm => some (arm.2,bs)
      | none => if b = 117 then SerdeHexBridge.unicode bs else none) = some (v,rest) at h
    cases he : SerdeScan.escapeProgram.find? (fun arm => arm.1 == b) with
    | none =>
      rw [he] at h
      by_cases hb : b = 117
      · simp [hb,SerdeHexBridge.unicode_eq] at h
        exact unicode_scalar h
      · simp [hb] at h
    | some arm =>
      rw [he] at h
      have mem := List.mem_of_find?_eq_some he
      have eq : arm.2 = v := congrArg Prod.fst (Option.some.inj h)
      rw [← eq]
      simp [SerdeScan.escapeProgram] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem character_val (v : Nat) (valid : Char.isValidCharNat v) :
    (Char.ofNat v).val = UInt32.ofNat v := by
  unfold Char.ofNat
  rw [dif_pos valid]
  apply UInt32.toNat.inj
  simp [Char.ofNatAux,UInt32.toNat_ofNat, Nat.mod_eq_of_lt (Char.isValidUInt32 v valid)]

/-- The reviewed WTF-8 writes agree exactly with UTF-8 on every scalar
reachable through the validating escape path. -/
theorem encode_scalar (v : Nat) (valid : Char.isValidCharNat v) :
    encode (UInt32.ofNat v) = String.utf8EncodeChar (Char.ofNat v) := by
  rw [← character_val v valid, encode_eq]

/-- The borrowed and copied result branches both validate their chosen
slice with str::from_utf8. The model represents that slice by scratch. -/
def finish (scratch : List UInt8) (rest : Bytes) : Option (String × Bytes) :=
  (String.fromUTF8? scratch.toByteArray).map fun s => (s,rest)

/-- Erase the scratch capacity and borrowed/owned distinction. Each ordinary
byte is copied eagerly, which preserves the selected bytes and cursor. -/
def loop : Nat → Bytes → List UInt8 → Option (String × Bytes)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, b :: bs, scratch =>
    if b = 34 then finish scratch bs
    else if b = 92 then do
      let (n,rest) ← SerdeHexBridge.parseEscape bs
      loop fuel rest (scratch ++ encode (UInt32.ofNat n))
    else if b < 32 then none
    else loop fuel bs (scratch ++ [UInt8.ofNat b])

theorem loop_eq (fuel : Nat) (bs : Bytes) (scratch : List UInt8) :
    loop fuel bs scratch = stringLoop fuel bs scratch.reverse := by
  induction fuel generalizing bs scratch with
  | zero => rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [loop,stringLoop]
      split
      · simp [finish,List.reverse_reverse]
      · split
        · cases h : SerdeHexBridge.parseEscape bs with
          | none => simp [← SerdeHexBridge.parseEscape_eq,h,Bind.bind,Option.bind]
          | some result =>
            obtain ⟨n,rest⟩ := result
            simp [← SerdeHexBridge.parseEscape_eq,h,Bind.bind,Option.bind,ih,List.reverse_append,
              encode_scalar n (escape_scalar h)]
            rfl
        · split
          · rfl
          · rw [ih,List.reverse_append]
            rfl

def read (bs : Bytes) : Option (String × Bytes) := loop (bs.length + 1) bs []

theorem read_eq (bs : Bytes) : read bs = readString bs := by
  simp [read,readString,loop_eq]

/-! The complete selected source routines are checked against the locked
read.rs. The cursor, run-copy and scratch interpretations are reviewed Rust
semantics. The SWAR search itself and manufacturing a Rust str from valid
bytes remain library semantics; the model uses their scalar specifications. -/

def sliceLoopSource : String := "    fn parse_str_bytes<'s, T, F>(\n        &'s mut self,\n        scratch: &'s mut Vec<u8>,\n        validate: bool,\n        result: F,\n    ) -> Result<Reference<'a, 's, T>>\n    where\n        T: ?Sized + 's,\n        F: for<'f> FnOnce(&'s Self, &'f [u8]) -> Result<&'f T>,\n    {\n        // Index of the first byte not yet copied into the scratch space.\n        let mut start = self.index;\n\n        loop {\n            self.skip_to_escape(validate);\n            if self.index == self.slice.len() {\n                return error(self, ErrorCode::EofWhileParsingString);\n            }\n            match self.slice[self.index] {\n                b'\"' => {\n                    if scratch.is_empty() {\n                        // Fast path: return a slice of the raw JSON without any\n                        // copying.\n                        let borrowed = &self.slice[start..self.index];\n                        self.index += 1;\n                        return result(self, borrowed).map(Reference::Borrowed);\n                    } else {\n                        scratch.extend_from_slice(&self.slice[start..self.index]);\n                        self.index += 1;\n                        return result(self, scratch).map(Reference::Copied);\n                    }\n                }\n                b'\\\\' => {\n                    scratch.extend_from_slice(&self.slice[start..self.index]);\n                    self.index += 1;\n                    tri!(parse_escape(self, validate, scratch));\n                    start = self.index;\n                }\n                _ => {\n                    self.index += 1;\n                    return error(self, ErrorCode::ControlCharacterWhileParsingString);\n                }\n            }\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem sliceLoopSource_checked :
    SerdeScan.hasAt SerdeScan.readSource 16607 sliceLoopSource = true := by decide

def skipSource : String := "    fn skip_to_escape(&mut self, forbid_control_characters: bool) {\n        // Immediately bail-out on empty strings and consecutive escapes (e.g. \\u041b\\u0435)\n        if self.index == self.slice.len()\n            || is_escape(self.slice[self.index], forbid_control_characters)\n        {\n            return;\n        }\n        self.index += 1;\n\n        let rest = &self.slice[self.index..];\n\n        if !forbid_control_characters {\n            self.index += memchr::memchr2(b'\"', b'\\\\', rest).unwrap_or(rest.len());\n            return;\n        }\n\n        // We wish to find the first byte in range 0x00..=0x1F or \" or \\. Ideally, we'd use\n        // something akin to memchr3, but the memchr crate does not support this at the moment.\n        // Therefore, we use a variation on Mycroft's algorithm [1] to provide performance better\n        // than a naive loop. It runs faster than equivalent two-pass memchr2+SWAR code on\n        // benchmarks and it's cross-platform, so probably the right fit.\n        // [1]: https://groups.google.com/forum/#!original/comp.lang.c/2HtQXvg7iKc/xOJeipH6KLMJ\n\n        #[cfg(fast_arithmetic = \"64\")]\n        type Chunk = u64;\n        #[cfg(fast_arithmetic = \"32\")]\n        type Chunk = u32;\n\n        const STEP: usize = mem::size_of::<Chunk>();\n        const ONE_BYTES: Chunk = Chunk::MAX / 255; // 0x0101...01\n\n        for chunk in rest.chunks_exact(STEP) {\n            let chars = Chunk::from_le_bytes(chunk.try_into().unwrap());\n            let contains_ctrl = chars.wrapping_sub(ONE_BYTES * 0x20) & !chars;\n            let chars_quote = chars ^ (ONE_BYTES * Chunk::from(b'\"'));\n            let contains_quote = chars_quote.wrapping_sub(ONE_BYTES) & !chars_quote;\n            let chars_backslash = chars ^ (ONE_BYTES * Chunk::from(b'\\\\'));\n            let contains_backslash = chars_backslash.wrapping_sub(ONE_BYTES) & !chars_backslash;\n            let masked = (contains_ctrl | contains_quote | contains_backslash) & (ONE_BYTES << 7);\n            if masked != 0 {\n                // SAFETY: chunk is in-bounds for slice\n                self.index = unsafe { chunk.as_ptr().offset_from(self.slice.as_ptr()) } as usize\n                    + masked.trailing_zeros() as usize / 8;\n                return;\n            }\n        }\n\n        self.index += rest.len() / STEP * STEP;\n        self.skip_to_escape_slow();\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem skipSource_checked :
    SerdeScan.hasAt SerdeScan.readSource 13825 skipSource = true := by decide

def slowSkipSource : String := "    fn skip_to_escape_slow(&mut self) {\n        while self.index < self.slice.len() && !is_escape(self.slice[self.index], true) {\n            self.index += 1;\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem slowSkipSource_checked :
    SerdeScan.hasAt SerdeScan.readSource 16213 slowSkipSource = true := by decide

def escapePredicateSource : String := "fn is_escape(ch: u8, including_control_characters: bool) -> bool {\n    ch == b'\"' || ch == b'\\\\' || (including_control_characters && ch < 0x20)\n}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem escapePredicateSource_checked :
    SerdeScan.hasAt SerdeScan.readSource 27518 escapePredicateSource = true := by decide

def utf8ResultSource : String := "fn as_str<'de, 's, R: Read<'de>>(read: &R, slice: &'s [u8]) -> Result<&'s str> {\n    match str::from_utf8(slice) {\n        Ok(s) => Ok(s),\n        Err(err) => {\n            // Point at the first invalid UTF-8 byte. `read` is positioned at\n            // the closing quote of the string whose content is `slice`. If the\n            // JSON string contained escape sequences, the column position is\n            // approximate.\n            let position = read.position();\n            Err(Error::syntax(\n                ErrorCode::InvalidUnicodeCodePoint,\n                position.line,\n                position\n                    .column\n                    .saturating_sub(slice.len() - err.valid_up_to()),\n            ))\n        }\n    }\n}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem utf8ResultSource_checked :
    SerdeScan.hasAt SerdeScan.readSource 28292 utf8ResultSource = true := by decide

def wtf8Source : String := "fn push_wtf8_codepoint(n: u32, scratch: &mut Vec<u8>) {\n    if n < 0x80 {\n        scratch.push(n as u8);\n        return;\n    }\n\n    scratch.reserve(4);\n\n    // SAFETY: After the `reserve` call, `scratch` has at least 4 bytes of\n    // allocated but uninitialized memory after its last initialized byte, which\n    // is where `ptr` points. All reachable match arms write `encoded_len` bytes\n    // to that region and update the length accordingly, and `encoded_len` is\n    // always <= 4.\n    unsafe {\n        let ptr = scratch.as_mut_ptr().add(scratch.len());\n\n        let encoded_len = match n {\n            0..=0x7F => unreachable!(),\n            0x80..=0x7FF => {\n                ptr.write(((n >> 6) & 0b0001_1111) as u8 | 0b1100_0000);\n                2\n            }\n            0x800..=0xFFFF => {\n                ptr.write(((n >> 12) & 0b0000_1111) as u8 | 0b1110_0000);\n                ptr.add(1)\n                    .write(((n >> 6) & 0b0011_1111) as u8 | 0b1000_0000);\n                3\n            }\n            0x1_0000..=0x10_FFFF => {\n                ptr.write(((n >> 18) & 0b0000_0111) as u8 | 0b1111_0000);\n                ptr.add(1)\n                    .write(((n >> 12) & 0b0011_1111) as u8 | 0b1000_0000);\n                ptr.add(2)\n                    .write(((n >> 6) & 0b0011_1111) as u8 | 0b1000_0000);\n                4\n            }\n            0x11_0000.. => unreachable!(),\n        };\n        ptr.add(encoded_len - 1)\n            .write((n & 0b0011_1111) as u8 | 0b1000_0000);\n\n        scratch.set_len(scratch.len() + encoded_len);\n    }\n}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem wtf8Source_checked :
    SerdeScan.hasAt SerdeScan.readSource 32683 wtf8Source = true := by decide

def validateCallSource : String := "    fn parse_str<'s>(&'s mut self, scratch: &'s mut Vec<u8>) -> Result<Reference<'a, 's, str>> {\n        self.parse_str_bytes(scratch, true, as_str)\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem validateCallSource_checked :
    SerdeScan.hasAt SerdeScan.readSource 19563 validateCallSource = true := by decide

end Truco.SerdeString
