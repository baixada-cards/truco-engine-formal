import Truco.SerdeScan

/-! Source-witnessed one-step token routing for serde_json's `deserialize_any`.
Visitor calls are represented by their result grammars. Recursive containers,
string parsing and numeric conversion remain separate calls. The projection
for failures retains no line/column or consumed cursor. -/
namespace Truco.SerdeDispatch
open ByteJson SerdeScan Lean

/-- The complete source body includes whitespace, dispatch, visitor calls,
container termination and final error-position correction. -/
def dispatchSource : String := "    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value>\n    where\n        V: de::Visitor<'de>,\n    {\n        let peek = match tri!(self.parse_whitespace()) {\n            Some(b) => b,\n            None => {\n                return Err(self.peek_error(ErrorCode::EofWhileParsingValue));\n            }\n        };\n\n        let value = match peek {\n            b'n' => {\n                self.eat_char();\n                tri!(self.parse_ident(b\"ull\"));\n                visitor.visit_unit()\n            }\n            b't' => {\n                self.eat_char();\n                tri!(self.parse_ident(b\"rue\"));\n                visitor.visit_bool(true)\n            }\n            b'f' => {\n                self.eat_char();\n                tri!(self.parse_ident(b\"alse\"));\n                visitor.visit_bool(false)\n            }\n            b'-' => {\n                self.eat_char();\n                tri!(self.parse_any_number(false)).visit(visitor)\n            }\n            b'0'..=b'9' => tri!(self.parse_any_number(true)).visit(visitor),\n            b'\"' => {\n                self.eat_char();\n                self.scratch.clear();\n                match tri!(self.read.parse_str(&mut self.scratch)) {\n                    Reference::Borrowed(s) => visitor.visit_borrowed_str(s),\n                    Reference::Copied(s) => visitor.visit_str(s),\n                }\n            }\n            b'[' => {\n                check_recursion! {\n                    self.eat_char();\n                    let ret = visitor.visit_seq(SeqAccess::new(self));\n                }\n\n                match (ret, self.end_seq()) {\n                    (Ok(ret), Ok(())) => Ok(ret),\n                    (Err(err), _) | (_, Err(err)) => Err(err),\n                }\n            }\n            b'{' => {\n                check_recursion! {\n                    self.eat_char();\n                    let ret = visitor.visit_map(MapAccess::new(self));\n                }\n\n                match (ret, self.end_map()) {\n                    (Ok(ret), Ok(())) => Ok(ret),\n                    (Err(err), _) | (_, Err(err)) => Err(err),\n                }\n            }\n            _ => Err(self.peek_error(ErrorCode::ExpectedSomeValue)),\n        };\n\n        match value {\n            Ok(value) => Ok(value),\n            // The de::Error impl creates errors with unknown line and column.\n            // Fill in the position here by looking at the current index in the\n            // input. There is no way to tell whether this should call `error`\n            // or `peek_error` so pick the one that seems correct more often.\n            // Worst case, the position is off by one character.\n            Err(err) => Err(self.fix_position(err)),\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedDispatch : hasAt deSource 50791 dispatchSource = true := by decide

/-- Rust's number route is entered only for the minus sign or a decimal
first byte. Number parsing itself is delegated. -/
def gatedNumber : Bytes → Option (Json × Bytes)
  | [] => none
  | b :: bs => if b = 45 || (48 ≤ b && b ≤ 57) then readNumber (b :: bs) else none

theorem readNumberGate_eq (bs : Bytes) : gatedNumber bs = readNumber bs := by
  cases bs with
  | nil => rfl
  | cons b tail =>
    by_cases minus : b = 45
    · subst b; rfl
    by_cases range : 48 ≤ b ∧ b ≤ 57
    · simp [gatedNumber, minus, range.1, range.2]
    · have nonzero : b ≠ 48 := by omega
      have notDigit : digit b = none := by
        unfold digit
        simp [range]
      have gn : gatedNumber (b :: tail) = none := by simp [gatedNumber, minus, range]
      rw [gn]
      have id : integerDigits (b :: tail) = none := by
        unfold integerDigits
        split <;> simp_all
      unfold readNumber
      split
      rename_i neg xs heq
      split at heq <;> simp_all [Bind.bind,Option.bind]

/-- For `n`, `t` and `f`, the source consumes the first byte, then executes
parse_ident. These route witnesses describe exactly the successful full
prefixes, while failed identifiers have no projected result. -/
theorem null_prefix (bs rest : Bytes) : consumeIdent [117,108,108] bs = some rest ↔
    110 :: bs = [110,117,108,108] ++ rest := by simp [consumeIdent_iff]

theorem true_prefix (bs rest : Bytes) : consumeIdent [114,117,101] bs = some rest ↔
    116 :: bs = [116,114,117,101] ++ rest := by simp [consumeIdent_iff]

theorem false_prefix (bs rest : Bytes) : consumeIdent [97,108,115,101] bs = some rest ↔
    102 :: bs = [102,97,108,115,101] ++ rest := by simp [consumeIdent_iff]

/-- Fused dispatch after the source whitespace loop. The successful literal
arms use the complete prefix validated by parse_ident. Unknown bytes and
malformed identifiers fall through the gatedNumber check, which fails on
anything other than the minus or decimal-start routes. -/
def dispatch : Nat → Nat → Bytes → Option (Json × Bytes)
  | 0, _, _ => none
  | fuel + 1, depth, bs =>
    match runWhite whitespaceProgram bs with
    | 110 :: 117 :: 108 :: 108 :: rest => some (.null,rest)
    | 116 :: 114 :: 117 :: 101 :: rest => some (.bool true,rest)
    | 102 :: 97 :: 108 :: 115 :: 101 :: rest => some (.bool false,rest)
    | 34 :: rest => (readString rest).map fun (s,tail) => (.str s,tail)
    | 91 :: rest =>
      if depth = 0 then none else
      match runWhite whitespaceProgram rest with
      | 93 :: tail => some (.arr #[],tail)
      | tail => readArray fuel (depth - 1) tail []
    | 123 :: rest =>
      if depth = 0 then none else
      match runWhite whitespaceProgram rest with
      | 125 :: tail => some (Json.mkObj [],tail)
      | tail => readObject fuel (depth - 1) tail []
    | rest => gatedNumber rest

/-- Complete one-step token routing agrees for every byte list: this lemma
shares ByteJson's child grammar calls and structural fuel. Those calls need
their own equivalence proofs for end-to-end deserialization. -/
theorem dispatch_eq (fuel depth : Nat) (bs : Bytes) :
    dispatch fuel depth bs = readValue fuel depth bs := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [dispatch,readValue,runWhite_eq,readNumberGate_eq]
    split <;> try rfl
    all_goals split <;> simp_all
    all_goals split <;> simp_all

end Truco.SerdeDispatch
