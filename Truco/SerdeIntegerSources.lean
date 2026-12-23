import TrucoRust
import Truco.SerdeInteger

/-! Exact source witnesses for the scalar unsigned-byte projection. Offsets
are character offsets in the locked sources. The kernel checks the
complete selected arms using a prefix test. The source semantics are the reviewed restricted
translation in SerdeInteger. This is not a general Rust parser. -/
namespace Truco.SerdeInteger.Sources

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

def dropChunks : Nat → List Char → List Char
  | 0, xs => xs
  | n + 1, xs =>
    match xs.drop 512 with
    | [] => []
    | b :: bs => dropChunks n (b :: bs)

/-- Chunking reduces the kernel's evaluation stack without changing the
location semantics. -/
theorem dropChunks_eq (n : Nat) (xs : List Char) : dropChunks n xs = xs.drop (512 * n) := by
  induction n generalizing xs with
  | zero => simp [dropChunks]
  | succ n ih =>
    unfold dropChunks
    split
    · rename_i eq
      have bound := List.drop_eq_nil_iff.mp eq
      rw [List.drop_eq_nil_of_le (by omega)]
    · rename_i b bs eq
      rw [ih, ← eq, List.drop_drop]
      congr 1
      omega

def hasAt (source : String) (offset : Nat) (fragment : String) : Bool :=
  fragment.toList.isPrefixOf ((dropChunks (offset / 512) source.toList).drop (offset % 512))

/-- Every successful check compares the fragment with the literal source
characters at the stated character offset. -/
theorem hasAt_eq (source : String) (offset : Nat) (fragment : String) :
    hasAt source offset fragment = fragment.toList.isPrefixOf (source.toList.drop offset) := by
  unfold hasAt
  rw [dropChunks_eq, List.drop_drop]
  congr 2
  have h := Nat.mod_add_div offset 512
  omega

def jsonDe := include_str "../.lake/serde_json/src/de.rs"

theorem overflow_source : hasAt jsonDe 2997
    "macro_rules! overflow {\n    ($a:ident * 10 + $b:ident, $c:expr) => {\n        match $c {\n            c => $a >= c / 10 && ($a > c / 10 || $b > c % 10),\n        }\n    };\n}" = true := by decide



theorem integer_source : hasAt jsonDe 14615
    "    fn parse_integer(&mut self, positive: bool) -> Result<ParserNumber> {\n        let next = match tri!(self.next_char()) {\n            Some(b) => b,\n            None => {\n                return Err(self.error(ErrorCode::EofWhileParsingValue));\n            }\n        };\n\n        match next {\n            b'0' => {\n                // There can be only one leading '0'.\n                match tri!(self.peek_or_null()) {\n                    b'0'..=b'9' => Err(self.peek_error(ErrorCode::InvalidNumber)),\n                    _ => self.parse_number(positive, 0),\n                }\n            }\n            c @ b'1'..=b'9' => {\n                let mut significand = (c - b'0') as u64;\n\n                loop {\n                    match tri!(self.peek_or_null()) {\n                        c @ b'0'..=b'9' => {\n                            let digit = (c - b'0') as u64;\n\n                            // We need to be careful with overflow. If we can,\n                            // try to keep the number as a `u64` until we grow\n                            // too large. At that point, switch to parsing the\n                            // value as a `f64`.\n                            if overflow!(significand * 10 + digit, u64::MAX) {\n                                return Ok(ParserNumber::F64(tri!(\n                                    self.parse_long_integer(positive, significand),\n                                )));\n                            }\n\n                            self.eat_char();\n                            significand = significand * 10 + digit;\n                        }\n                        _ => {\n                            return self.parse_number(positive, significand);\n                        }\n                    }\n                }\n            }\n            _ => Err(self.error(ErrorCode::InvalidNumber)),\n        }\n    }" = true := by decide

theorem number_source : hasAt jsonDe 16465
    "    fn parse_number(&mut self, positive: bool, significand: u64) -> Result<ParserNumber> {\n        Ok(match tri!(self.peek_or_null()) {\n            b'.' => ParserNumber::F64(tri!(self.parse_decimal(positive, significand, 0))),\n            b'e' | b'E' => ParserNumber::F64(tri!(self.parse_exponent(positive, significand, 0))),\n            _ => {\n                if positive {\n                    ParserNumber::U64(significand)\n                } else {\n                    let neg = (significand as i64).wrapping_neg();\n\n                    // Convert into a float if we underflow, or on `-0`.\n                    if neg >= 0 {\n                        ParserNumber::F64(-(significand as f64))\n                    } else {\n                        ParserNumber::I64(neg)\n                    }\n                }\n            }\n        })\n    }" = true := by decide

theorem anyNumber_source : hasAt jsonDe 30845
    "    #[cfg(not(feature = \"arbitrary_precision\"))]\n    fn parse_any_number(&mut self, positive: bool) -> Result<ParserNumber> {\n        self.parse_integer(positive)\n    }" = true := by decide

theorem dispatch_source : hasAt jsonDe 3328
    "    fn visit<'de, V>(self, visitor: V) -> Result<V::Value>\n    where\n        V: de::Visitor<'de>,\n    {\n        match self {\n            ParserNumber::F64(x) => visitor.visit_f64(x),\n            ParserNumber::U64(x) => visitor.visit_u64(x),\n            ParserNumber::I64(x) => visitor.visit_i64(x),\n            #[cfg(feature = \"arbitrary_precision\")]\n            ParserNumber::String(x) => visitor.visit_map(NumberDeserializer { number: x.into() }),\n        }\n    }" = true := by decide

theorem anyNumericArms_source : hasAt jsonDe 51614
    "            b'-' => {\n                self.eat_char();\n                tri!(self.parse_any_number(false)).visit(visitor)\n            }\n            b'0'..=b'9' => tri!(self.parse_any_number(true)).visit(visitor)," = true := by decide

def valueDe := include_str "../.lake/serde_json/src/value/de.rs"

theorem valueSigned_source : hasAt valueDe 1225
    "            fn visit_i64<E>(self, value: i64) -> Result<Value, E> {\n                Ok(Value::Number(value.into()))\n            }" = true := by decide

theorem valueUnsigned_source : hasAt valueDe 1662
    "            fn visit_u64<E>(self, value: u64) -> Result<Value, E> {\n                Ok(Value::Number(value.into()))\n            }" = true := by decide

theorem valueFloat_source : hasAt valueDe 2099
    "            fn visit_f64<E>(self, value: f64) -> Result<Value, E> {\n                Ok(Number::from_f64(value).map_or(Value::Null, Value::Number))\n            }" = true := by decide

theorem valueNumber_source : hasAt valueDe 5354
    "macro_rules! deserialize_number {\n    ($method:ident) => {\n        #[cfg(not(feature = \"arbitrary_precision\"))]\n        fn $method<V>(self, visitor: V) -> Result<V::Value, Error>\n        where\n            V: Visitor<'de>,\n        {\n            match self {\n                Value::Number(n) => n.deserialize_any(visitor),\n                _ => Err(self.invalid_type(&visitor)),\n            }\n        }\n\n        #[cfg(feature = \"arbitrary_precision\")]\n        fn $method<V>(self, visitor: V) -> Result<V::Value, Error>\n        where\n            V: Visitor<'de>,\n        {\n            match self {\n                Value::Number(n) => n.$method(visitor),\n                _ => self.deserialize_any(visitor),\n            }\n        }\n    };\n}" = true := by decide

theorem u8Route_source : hasAt valueDe 9473
    "    deserialize_number!(deserialize_u8);" = true := by decide

def numberSource := include_str "../.lake/serde_json/src/number.rs"

theorem floatTag_source : hasAt numberSource 5822
    "    pub fn from_f64(f: f64) -> Option<Number> {\n        if f.is_finite() {\n            let n = {\n                #[cfg(not(feature = \"arbitrary_precision\"))]\n                {\n                    N::Float(f)\n                }\n                #[cfg(feature = \"arbitrary_precision\")]\n                {\n                    zmij::Buffer::new().format_finite(f).to_owned()\n                }\n            };\n            Some(Number { n })\n        } else {\n            None\n        }\n    }" = true := by decide

theorem numberAny_source : hasAt numberSource 16721
    "macro_rules! deserialize_any {\n    (@expand [$($num_string:tt)*]) => {\n        #[cfg(not(feature = \"arbitrary_precision\"))]\n        fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Error>\n        where\n            V: Visitor<'de>,\n        {\n            match self.n {\n                N::PosInt(u) => visitor.visit_u64(u),\n                N::NegInt(i) => visitor.visit_i64(i),\n                N::Float(f) => visitor.visit_f64(f),\n            }\n        }\n\n        #[cfg(feature = \"arbitrary_precision\")]" = true := by decide

theorem unsignedTag_source : hasAt numberSource 23300
    "macro_rules! impl_from_unsigned {\n    (\n        $($ty:ty),*\n    ) => {\n        $(\n            impl From<$ty> for Number {\n                fn from(u: $ty) -> Self {\n                    let n = {\n                        #[cfg(not(feature = \"arbitrary_precision\"))]\n                        { N::PosInt(u as u64) }\n                        #[cfg(feature = \"arbitrary_precision\")]\n                        {\n                            itoa::Buffer::new().format(u).to_owned()\n                        }\n                    };\n                    Number { n }\n                }\n            }\n        )*\n    };\n}" = true := by decide

theorem signedTag_source : hasAt numberSource 23905
    "macro_rules! impl_from_signed {\n    (\n        $($ty:ty),*\n    ) => {\n        $(\n            impl From<$ty> for Number {\n                fn from(i: $ty) -> Self {\n                    let n = {\n                        #[cfg(not(feature = \"arbitrary_precision\"))]\n                        {\n                            if i < 0 {\n                                N::NegInt(i as i64)\n                            } else {\n                                N::PosInt(i as u64)\n                            }\n                        }\n                        #[cfg(feature = \"arbitrary_precision\")]\n                        {\n                            itoa::Buffer::new().format(i).to_owned()\n                        }\n                    };\n                    Number { n }\n                }\n            }\n        )*\n    };\n}" = true := by decide

theorem tagsApplied_source : hasAt numberSource 24722
    "impl_from_unsigned!(u8, u16, u32, u64, usize);\nimpl_from_signed!(i8, i16, i32, i64, isize);" = true := by decide

def coreImpl := include_str "../.lake/serde_core/src/de/impls.rs"

theorem signedVisitor_source : hasAt coreImpl 8012
    "macro_rules! int_to_uint {\n    ($ty:ident : $visit:ident) => {\n        #[inline]\n        fn $visit<E>(self, v: $ty) -> Result<Self::Value, E>\n        where\n            E: Error,\n        {\n            if 0 <= v {\n                #[allow(irrefutable_let_patterns)]\n                if let Ok(v) = Self::Value::try_from(v as u64) {\n                    return Ok(v as Self::Value);\n                }\n            }\n            Err(Error::invalid_value(Unexpected::Signed(v as i64), &self))\n        }\n    };\n\n    (nonzero" = true := by decide

theorem unsignedVisitor_source : hasAt coreImpl 9515
    "macro_rules! uint_to_self {\n    ($ty:ident : $visit:ident) => {\n        #[inline]\n        fn $visit<E>(self, v: $ty) -> Result<Self::Value, E>\n        where\n            E: Error,\n        {\n            Self::Value::try_from(v as u64)\n                .map_err(|_| Error::invalid_value(Unexpected::Unsigned(v as u64), &self))\n        }\n    };\n\n    (nonzero" = true := by decide

theorem byteVisitor_source : hasAt coreImpl 11867
    "impl_deserialize_num! {\n    u8, NonZeroU8, deserialize_u8\n    num_self!(u8:visit_u8);\n    int_to_uint!(i8:visit_i8 i16:visit_i16 i32:visit_i32 i64:visit_i64);\n    uint_to_self!(u16:visit_u16 u32:visit_u32 u64:visit_u64);\n}" = true := by decide

def coreVisitor := include_str "../.lake/serde_core/src/de/mod.rs"

theorem rejectFloat_source : hasAt coreVisitor 54017
    "    fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>\n    where\n        E: Error,\n    {\n        Err(Error::invalid_type(Unexpected::Float(v), &self))\n    }" = true := by decide

def lockSource := include_str (Truco.RustInputs.root / "Cargo.lock")

theorem lockedJson_source : hasAt lockSource 6544
    "name = \"serde_json\"\nversion = \"1.0.157\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"debc07d7854b58dfc9e9b75c1ed833dbc8fa7e5a1458fc0c7e33d217567eb9cc\"" = true := by decide

theorem lockedCore_source : hasAt lockSource 6055
    "name = \"serde_core\"\nversion = \"1.0.229\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"67dca2c9c51e58a4791a4b1ed58308b39c64224d349a935ab5039aa360942a48\"" = true := by decide

def oracleSource := include_str "../oracle.rs"

theorem oracleParse_source : hasAt oracleSource 2225
    "        let j: Value = serde_json::from_slice(&payload).unwrap_or(Value::Null);" = true := by decide

theorem oracleValue_source : hasAt oracleSource 335
    "        serde_json::from_value($value.clone()).map_err(|_| EngineError::InvalidInitialState)?" = true := by decide

end Truco.SerdeInteger.Sources
