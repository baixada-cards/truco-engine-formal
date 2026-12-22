import Truco.SerdeScan

namespace Truco.SerdeEnd
open ByteJson SerdeScan

def endSource : String := "    pub fn end(&mut self) -> Result<()> {\n        match tri!(self.parse_whitespace()) {\n            Some(_) => Err(self.peek_error(ErrorCode::TrailingCharacters)),\n            None => Ok(()),\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedEnd : hasAt deSource 4587 endSource = true := by decide

def newSource : String := "    pub fn new(read: R) -> Self {\n        Deserializer {\n            read,\n            scratch: Vec::new(),\n            remaining_depth: 128,\n            #[cfg(feature = \"float_roundtrip\")]\n            single_precision: false,\n            #[cfg(feature = \"unbounded_depth\")]\n            disable_recursion_limit: false,\n        }\n    }"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedNew : hasAt deSource 1755 newSource = true := by decide

def recursionSource : String := "macro_rules! check_recursion {\n    ($this:ident $($body:tt)*) => {\n        if_checking_recursion_limit! {\n            $this.remaining_depth -= 1;\n            if $this.remaining_depth == 0 {\n                return Err($this.peek_error(ErrorCode::RecursionLimitExceeded));\n            }\n        }\n\n        $this $($body)*\n\n        if_checking_recursion_limit! {\n            $this.remaining_depth += 1;\n        }\n    };\n}"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkedRecursion : hasAt deSource 50259 recursionSource = true := by decide

/-- Successful end requires an EOF after the source whitespace loop. -/
def acceptsEnd (bytes : Bytes) : Bool := (runWhite whitespaceProgram bytes).isEmpty

theorem acceptsEnd_eq (bytes : Bytes) : acceptsEnd bytes = (skipSpace bytes).isEmpty := by
  simp [acceptsEnd,runWhite_eq]

/-- Recursion consumes one unit before entering a container and rejects zero.
With remaining_depth = d + 1, this is exactly ByteJson's gate at depth d. -/
def enter (remaining : Nat) : Option Nat :=
  let next := remaining - 1
  if next = 0 then none else some next

theorem enter_eq (d : Nat) : enter (d + 1) =
    if d = 0 then none else some d := by simp [enter]

theorem initialDepth : 128 = 127 + 1 := rfl

end Truco.SerdeEnd
