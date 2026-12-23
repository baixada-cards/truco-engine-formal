import TrucoRust
import Truco.SerdeDispatch
import Truco.SerdeEnd

/-! Source-linked recursive interpretation of the JSON Value visitor and the
slice deserializer's container access operations. Rust's growing arrays and
object entries are represented in forward order. The projection ignores error
positions, uses an explicit structural fuel, and folds object entries through
Lean's `Json.mkObj`. The scalar string and number readers are parameters so
the independent grammar bridges can be composed separately. -/
namespace Truco.SerdeVisitor
open ByteJson SerdeScan SerdeDispatch SerdeEnd Lean

def valueSource : String := include_str "../.lake/serde_json/src/value/de.rs"

def visitorBody : String := "impl<'de> Deserialize<'de> for Value {\n    #[inline]\n    fn deserialize<D>(deserializer: D) -> Result<Value, D::Error>\n    where\n        D: serde::Deserializer<'de>,\n    {\n        struct ValueVisitor;\n\n        impl<'de> Visitor<'de> for ValueVisitor {\n            type Value = Value;\n\n            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {\n                formatter.write_str(\"any valid JSON value\")\n            }\n\n            #[inline]\n            fn visit_bool<E>(self, value: bool) -> Result<Value, E> {\n                Ok(Value::Bool(value))\n            }\n\n            #[inline]\n            fn visit_i64<E>(self, value: i64) -> Result<Value, E> {\n                Ok(Value::Number(value.into()))\n            }\n\n            fn visit_i128<E>(self, value: i128) -> Result<Value, E>\n            where\n                E: serde::de::Error,\n            {\n                let de = serde::de::value::I128Deserializer::new(value);\n                Number::deserialize(de).map(Value::Number)\n            }\n\n            #[inline]\n            fn visit_u64<E>(self, value: u64) -> Result<Value, E> {\n                Ok(Value::Number(value.into()))\n            }\n\n            fn visit_u128<E>(self, value: u128) -> Result<Value, E>\n            where\n                E: serde::de::Error,\n            {\n                let de = serde::de::value::U128Deserializer::new(value);\n                Number::deserialize(de).map(Value::Number)\n            }\n\n            #[inline]\n            fn visit_f64<E>(self, value: f64) -> Result<Value, E> {\n                Ok(Number::from_f64(value).map_or(Value::Null, Value::Number))\n            }\n\n            #[cfg(any(feature = \"std\", feature = \"alloc\"))]\n            #[inline]\n            fn visit_str<E>(self, value: &str) -> Result<Value, E>\n            where\n                E: serde::de::Error,\n            {\n                self.visit_string(String::from(value))\n            }\n\n            #[cfg(any(feature = \"std\", feature = \"alloc\"))]\n            #[inline]\n            fn visit_string<E>(self, value: String) -> Result<Value, E> {\n                Ok(Value::String(value))\n            }\n\n            #[inline]\n            fn visit_none<E>(self) -> Result<Value, E> {\n                Ok(Value::Null)\n            }\n\n            #[inline]\n            fn visit_some<D>(self, deserializer: D) -> Result<Value, D::Error>\n            where\n                D: serde::Deserializer<'de>,\n            {\n                Deserialize::deserialize(deserializer)\n            }\n\n            #[inline]\n            fn visit_unit<E>(self) -> Result<Value, E> {\n                Ok(Value::Null)\n            }\n\n            #[inline]\n            fn visit_seq<V>(self, mut visitor: V) -> Result<Value, V::Error>\n            where\n                V: SeqAccess<'de>,\n            {\n                let mut vec = Vec::new();\n\n                while let Some(elem) = tri!(visitor.next_element()) {\n                    vec.push(elem);\n                }\n\n                Ok(Value::Array(vec))\n            }\n\n            #[cfg(any(feature = \"std\", feature = \"alloc\"))]\n            fn visit_map<V>(self, mut visitor: V) -> Result<Value, V::Error>\n            where\n                V: MapAccess<'de>,\n            {\n                match tri!(visitor.next_key_seed(KeyClassifier)) {\n                    #[cfg(feature = \"arbitrary_precision\")]\n                    Some(KeyClass::Number) => {\n                        let number: NumberFromString = tri!(visitor.next_value());\n                        Ok(Value::Number(number.value))\n                    }\n                    #[cfg(feature = \"raw_value\")]\n                    Some(KeyClass::RawValue) => {\n                        let value = tri!(visitor.next_value_seed(crate::raw::BoxedFromString));\n                        crate::from_str(value.get()).map_err(de::Error::custom)\n                    }\n                    Some(KeyClass::Map(first_key)) => {\n                        let mut values = Map::new();\n\n                        values.insert(first_key, tri!(visitor.next_value()));\n                        while let Some((key, value)) = tri!(visitor.next_entry()) {\n                            values.insert(key, value);\n                        }\n\n                        Ok(Value::Object(values))\n                    }\n                    None => Ok(Value::Object(Map::new())),\n                }\n            }\n        }\n\n        deserializer.deserialize_any(ValueVisitor)\n    }\n}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedVisitor : hasAt valueSource 616 visitorBody = true := by decide

def seqBody : String := "struct SeqAccess<'a, R: 'a> {\n    de: &'a mut Deserializer<R>,\n    first: bool,\n}\n\nimpl<'a, R: 'a> SeqAccess<'a, R> {\n    fn new(de: &'a mut Deserializer<R>) -> Self {\n        SeqAccess { de, first: true }\n    }\n}\n\nimpl<'de, 'a, R: Read<'de> + 'a> de::SeqAccess<'de> for SeqAccess<'a, R> {\n    type Error = Error;\n\n    fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>>\n    where\n        T: de::DeserializeSeed<'de>,\n    {\n        fn has_next_element<'de, 'a, R: Read<'de> + 'a>(\n            seq: &mut SeqAccess<'a, R>,\n        ) -> Result<bool> {\n            let peek = match tri!(seq.de.parse_whitespace()) {\n                Some(b) => b,\n                None => {\n                    return Err(seq.de.peek_error(ErrorCode::EofWhileParsingList));\n                }\n            };\n\n            if peek == b']' {\n                Ok(false)\n            } else if seq.first {\n                seq.first = false;\n                Ok(true)\n            } else if peek == b',' {\n                seq.de.eat_char();\n                match tri!(seq.de.parse_whitespace()) {\n                    Some(b']') => Err(seq.de.peek_error(ErrorCode::TrailingComma)),\n                    Some(_) => Ok(true),\n                    None => Err(seq.de.peek_error(ErrorCode::EofWhileParsingValue)),\n                }\n            } else {\n                Err(seq.de.peek_error(ErrorCode::ExpectedListCommaOrEnd))\n            }\n        }\n\n        if tri!(has_next_element(self)) {\n            Ok(Some(tri!(seed.deserialize(&mut *self.de))))\n        } else {\n            Ok(None)\n        }\n    }\n}\n"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedSeq : hasAt deSource 67549 seqBody = true := by decide

def mapBody : String := "struct MapAccess<'a, R: 'a> {\n    de: &'a mut Deserializer<R>,\n    first: bool,\n}\n\nimpl<'a, R: 'a> MapAccess<'a, R> {\n    fn new(de: &'a mut Deserializer<R>) -> Self {\n        MapAccess { de, first: true }\n    }\n}\n\nimpl<'de, 'a, R: Read<'de> + 'a> de::MapAccess<'de> for MapAccess<'a, R> {\n    type Error = Error;\n\n    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>>\n    where\n        K: de::DeserializeSeed<'de>,\n    {\n        fn has_next_key<'de, 'a, R: Read<'de> + 'a>(map: &mut MapAccess<'a, R>) -> Result<bool> {\n            let peek = match tri!(map.de.parse_whitespace()) {\n                Some(b) => b,\n                None => {\n                    return Err(map.de.peek_error(ErrorCode::EofWhileParsingObject));\n                }\n            };\n\n            if peek == b'}' {\n                Ok(false)\n            } else if map.first {\n                map.first = false;\n                if peek == b'\"' {\n                    Ok(true)\n                } else {\n                    Err(map.de.peek_error(ErrorCode::KeyMustBeAString))\n                }\n            } else if peek == b',' {\n                map.de.eat_char();\n                match tri!(map.de.parse_whitespace()) {\n                    Some(b'\"') => Ok(true),\n                    Some(b'}') => Err(map.de.peek_error(ErrorCode::TrailingComma)),\n                    Some(_) => Err(map.de.peek_error(ErrorCode::KeyMustBeAString)),\n                    None => Err(map.de.peek_error(ErrorCode::EofWhileParsingValue)),\n                }\n            } else {\n                Err(map.de.peek_error(ErrorCode::ExpectedObjectCommaOrEnd))\n            }\n        }\n\n        if tri!(has_next_key(self)) {\n            Ok(Some(tri!(seed.deserialize(MapKey { de: &mut *self.de }))))\n        } else {\n            Ok(None)\n        }\n    }\n\n    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value>\n    where\n        V: de::DeserializeSeed<'de>,\n    {\n        tri!(self.de.parse_object_colon());\n\n        seed.deserialize(&mut *self.de)\n    }\n}\n"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedMap : hasAt deSource 69139 mapBody = true := by decide

def endSeqBody : String := "    fn end_seq(&mut self) -> Result<()> {\n        match tri!(self.parse_whitespace()) {\n            Some(b']') => {\n                self.eat_char();\n                Ok(())\n            }\n            Some(b',') => {\n                self.eat_char();\n                match self.parse_whitespace() {\n                    Ok(Some(b']')) => Err(self.peek_error(ErrorCode::TrailingComma)),\n                    _ => Err(self.peek_error(ErrorCode::TrailingCharacters)),\n                }\n            }\n            Some(_) => Err(self.peek_error(ErrorCode::TrailingCharacters)),\n            None => Err(self.peek_error(ErrorCode::EofWhileParsingList)),\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedEndSeq : hasAt deSource 35152 endSeqBody = true := by decide

def endMapBody : String := "    fn end_map(&mut self) -> Result<()> {\n        match tri!(self.parse_whitespace()) {\n            Some(b'}') => {\n                self.eat_char();\n                Ok(())\n            }\n            Some(b',') => Err(self.peek_error(ErrorCode::TrailingComma)),\n            Some(_) => Err(self.peek_error(ErrorCode::TrailingCharacters)),\n            None => Err(self.peek_error(ErrorCode::EofWhileParsingObject)),\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedEndMap : hasAt deSource 35810 endMapBody = true := by decide

def colonBody : String := "    fn parse_object_colon(&mut self) -> Result<()> {\n        match tri!(self.parse_whitespace()) {\n            Some(b':') => {\n                self.eat_char();\n                Ok(())\n            }\n            Some(_) => Err(self.peek_error(ErrorCode::ExpectedColon)),\n            None => Err(self.peek_error(ErrorCode::EofWhileParsingObject)),\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedColon : hasAt deSource 34791 colonBody = true := by decide

abbrev Strings := Bytes → Option (String × Bytes)
abbrev Numbers := Bytes → Option (Json × Bytes)

/- The container access loops and their visitors are fused: a closing byte
terminates the visit, a comma continues, and a failed next entry propagates.
`acc ++ [entry]` models Rust's push/insert in encounter order. Object entries
are projected together by the final last-key-wins `Json.mkObj` fold. -/
mutual
  def value (strings : Strings) (numbers : Numbers) : Nat → Nat → Bytes → Option (Json × Bytes)
    | 0, _, _ => none
    | fuel + 1, depth, bs =>
      match runWhite whitespaceProgram bs with
      | 110 :: 117 :: 108 :: 108 :: rest => some (.null,rest)
      | 116 :: 114 :: 117 :: 101 :: rest => some (.bool true,rest)
      | 102 :: 97 :: 108 :: 115 :: 101 :: rest => some (.bool false,rest)
      | 34 :: rest => (strings rest).map fun (s,tail) => (.str s,tail)
      | 91 :: rest =>
        if depth = 0 then none else
        match runWhite whitespaceProgram rest with
        | 93 :: tail => some (.arr #[],tail)
        | tail => array strings numbers fuel (depth - 1) tail []
      | 123 :: rest =>
        if depth = 0 then none else
        match runWhite whitespaceProgram rest with
        | 125 :: tail => some (Json.mkObj [],tail)
        | tail => object strings numbers fuel (depth - 1) tail []
      | rest => numbers rest

  def array (strings : Strings) (numbers : Numbers) : Nat → Nat → Bytes → List Json → Option (Json × Bytes)
    | 0, _, _, _ => none
    | fuel + 1, depth, bs, acc => do
      let (v, rest) ← value strings numbers fuel depth bs
      let acc := acc ++ [v]
      match runWhite whitespaceProgram rest with
      | 93 :: tail => some (.arr acc.toArray,tail)
      | 44 :: tail => array strings numbers fuel depth tail acc
      | _ => none

  def object (strings : Strings) (numbers : Numbers) : Nat → Nat → Bytes → List (String × Json) → Option (Json × Bytes)
    | 0, _, _, _ => none
    | fuel + 1, depth, bs, acc =>
      match runWhite whitespaceProgram bs with
      | 34 :: rest => do
        let (key, rest) ← strings rest
        match runWhite whitespaceProgram rest with
        | 58 :: tail => do
          let (v, rest) ← value strings numbers fuel depth tail
          let acc := acc ++ [(key,v)]
          match runWhite whitespaceProgram rest with
          | 125 :: after => some (Json.mkObj acc,after)
          | 44 :: after => object strings numbers fuel depth after acc
          | _ => none
        | _ => none
      | _ => none
end

/-- Simultaneous induction compares the independently recursive visitor with
the original reverse-list reader, for any string and number callbacks with
the specified equality. -/
theorem visitor_eq (strings : Strings) (numbers : Numbers)
    (strEq : ∀ bs, strings bs = readString bs)
    (numEq : ∀ bs, numbers bs = readNumber bs)
    (fuel : Nat) :
    (∀ depth bs, value strings numbers fuel depth bs = readValue fuel depth bs) ∧
    (∀ depth bs acc, array strings numbers fuel depth bs acc.reverse = readArray fuel depth bs acc) ∧
    (∀ depth bs acc, object strings numbers fuel depth bs acc.reverse = readObject fuel depth bs acc) := by
  induction fuel with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    rcases ih with ⟨valEq,arrEq,objEq⟩
    refine ⟨?_,?_,?_⟩
    · intro depth bs
      have arr0 : ∀ d xs, array strings numbers fuel d xs [] = readArray fuel d xs [] :=
        fun d xs => arrEq d xs []
      have obj0 : ∀ d xs, object strings numbers fuel d xs [] = readObject fuel d xs [] :=
        fun d xs => objEq d xs []
      simp only [value, readValue, runWhite_eq, strEq, numEq,arr0,obj0]
      split <;> try rfl
      all_goals split <;> simp_all
      all_goals split <;> simp_all
    · intro depth bs acc
      have recEq : ∀ tail v, array strings numbers fuel depth tail (acc.reverse ++ [v]) =
          readArray fuel depth tail (v :: acc) := by
        intro tail v
        simpa only [List.reverse_cons] using arrEq depth tail (v :: acc)
      simp only [array,readArray,valEq,runWhite_eq,List.reverse_cons,recEq,Bind.bind,Option.bind]
      repeat' first | rfl | (split <;> simp_all)

    · intro depth bs acc
      have recEq : ∀ tail key v, object strings numbers fuel depth tail (acc.reverse ++ [(key,v)]) =
          readObject fuel depth tail ((key,v) :: acc) := by
        intro tail key v
        simpa only [List.reverse_cons] using objEq depth tail ((key,v) :: acc)
      simp only [object,readObject,runWhite_eq,strEq,valEq,List.reverse_cons,recEq,Bind.bind,Option.bind]
      repeat' first | rfl | (split <;> simp_all)

/-- The byte-level projection retains the same global UTF-8 precheck and
structural fuel as ByteJson; the source string and visitor calls are composed
through `visitor_eq`. -/
def parseWith (strings : Strings) (numbers : Numbers) (bs : ByteArray) : Option Json := do
  if !String.validateUTF8 bs then none else
  let bytes := bs.toList.map UInt8.toNat
  let (v,rest) ← value strings numbers (4 * bytes.length + 1) 127 bytes
  if acceptsEnd rest then some v else none

theorem parseWith_eq (strings : Strings) (numbers : Numbers)
    (strEq : ∀ bs, strings bs = readString bs)
    (numEq : ∀ bs, numbers bs = readNumber bs) (bs : ByteArray) :
    parseWith strings numbers bs = ByteJson.parse bs := by
  simp only [parseWith,ByteJson.parse,acceptsEnd_eq]
  rw [(visitor_eq strings numbers strEq numEq _).1]

/-- Recursive container and end-to-end byte equality with the scalar
grammars supplied by ByteJson. -/
def parse : ByteArray → Option Json := parseWith readString gatedNumber

theorem parse_eq (bs : ByteArray) : parse bs = ByteJson.parse bs :=
  parseWith_eq _ _ (fun _ => rfl) readNumberGate_eq bs

end Truco.SerdeVisitor
