import Truco.SerdeScan

/-! The validating SliceRead fast path detects three classes of sentinel
with whole-word wrapping subtraction. Borrow can mark later bytes, so the
claim is only about the first marked lane. The index is measured in bytes. -/
namespace Truco.SerdeChunk

def scanSource := "    fn skip_to_escape(&mut self, forbid_control_characters: bool) {\n        // Immediately bail-out on empty strings and consecutive escapes (e.g. \\u041b\\u0435)\n        if self.index == self.slice.len()\n            || is_escape(self.slice[self.index], forbid_control_characters)\n        {\n            return;\n        }\n        self.index += 1;\n\n        let rest = &self.slice[self.index..];\n\n        if !forbid_control_characters {\n            self.index += memchr::memchr2(b'\"', b'\\\\', rest).unwrap_or(rest.len());\n            return;\n        }\n\n        // We wish to find the first byte in range 0x00..=0x1F or \" or \\. Ideally, we'd use\n        // something akin to memchr3, but the memchr crate does not support this at the moment.\n        // Therefore, we use a variation on Mycroft's algorithm [1] to provide performance better\n        // than a naive loop. It runs faster than equivalent two-pass memchr2+SWAR code on\n        // benchmarks and it's cross-platform, so probably the right fit.\n        // [1]: https://groups.google.com/forum/#!original/comp.lang.c/2HtQXvg7iKc/xOJeipH6KLMJ\n\n        #[cfg(fast_arithmetic = \"64\")]\n        type Chunk = u64;\n        #[cfg(fast_arithmetic = \"32\")]\n        type Chunk = u32;\n\n        const STEP: usize = mem::size_of::<Chunk>();\n        const ONE_BYTES: Chunk = Chunk::MAX / 255; // 0x0101...01\n\n        for chunk in rest.chunks_exact(STEP) {\n            let chars = Chunk::from_le_bytes(chunk.try_into().unwrap());\n            let contains_ctrl = chars.wrapping_sub(ONE_BYTES * 0x20) & !chars;\n            let chars_quote = chars ^ (ONE_BYTES * Chunk::from(b'\"'));\n            let contains_quote = chars_quote.wrapping_sub(ONE_BYTES) & !chars_quote;\n            let chars_backslash = chars ^ (ONE_BYTES * Chunk::from(b'\\\\'));\n            let contains_backslash = chars_backslash.wrapping_sub(ONE_BYTES) & !chars_backslash;\n            let masked = (contains_ctrl | contains_quote | contains_backslash) & (ONE_BYTES << 7);\n            if masked != 0 {\n                // SAFETY: chunk is in-bounds for slice\n                self.index = unsafe { chunk.as_ptr().offset_from(self.slice.as_ptr()) } as usize\n                    + masked.trailing_zeros() as usize / 8;\n                return;\n            }\n        }\n\n        self.index += rest.len() / STEP * STEP;\n        self.skip_to_escape_slow();\n    }\n\n    #[cold]\n    #[inline(never)]\n    fn skip_to_escape_slow(&mut self) {\n        while self.index < self.slice.len() && !is_escape(self.slice[self.index], true) {\n            self.index += 1;\n        }\n    }\n"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked : SerdeScan.hasAt SerdeScan.readSource 13825 scanSource = true := by decide

def broadcast (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b + 256 * broadcast b n

theorem broadcast_bound (b n : Nat) (small : b < 256) : broadcast b n < 256^n := by
  induction n with
  | zero => simp [broadcast]
  | succ n ih => rw [broadcast,Nat.pow_succ]; omega

theorem broadcast_eq (b n : Nat) : broadcast b n = broadcast 1 n * b := by
  induction n with
  | zero => simp [broadcast]
  | succ n ih => rw [broadcast,broadcast,ih,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]

/-- Keep the extra carry above the word. Only the low n bytes are read. -/
def sub (n x k : Nat) := x + 256^n - broadcast k n

theorem low (n x k : Nat) (small : k < 256) :
    sub (n+1) x k % 256 = (x % 256 + 256 - k) % 256 := by
  have bound := broadcast_bound k n small
  unfold sub
  rw [broadcast,Nat.pow_succ]
  omega

theorem high (n x k : Nat) (small : k < 256) (noBorrow : k ≤ x % 256) :
    sub (n+1) x k / 256 = sub n (x / 256) k := by
  have bound := broadcast_bound k n small
  unfold sub
  rw [broadcast,Nat.pow_succ]
  omega

def mark (x y : Nat) := decide (y % 256 ≥ 128 ∧ x % 256 < 128)

def escape (x : Nat) := x == 34 || x == 92 || decide (x < 32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem byte_test : ∀ b : Fin 256,
    let x := b.val
    let q := x ^^^ 34
    let s := x ^^^ 92
    (mark x (x + 256 - 32) || mark q (q + 256 - 1) || mark s (s + 256 - 1)) = escape x ∧
    (escape x = false → 32 ≤ x ∧ 1 ≤ q ∧ 1 ≤ s) := by decide

/-- Inspect the high bit of each little-endian lane, in trailing-bit order. -/
def trailing : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _ => 0
  | n+1, x,q,s,u,v,w =>
    if mark x u || mark q v || mark s w then 0
    else 1 + trailing n (x/256) (q/256) (s/256) (u/256) (v/256) (w/256)

def fast (n x : Nat) :=
  let q := x ^^^ broadcast 34 n
  let s := x ^^^ broadcast 92 n
  trailing n x q s (sub n x 32) (sub n q 1) (sub n s 1)

def scalar : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if escape (x % 256) then 0 else 1 + scalar n (x/256)

theorem xor_low (n x k : Nat) (small : k < 256) :
    (x ^^^ broadcast k (n+1)) % 256 = x % 256 ^^^ k := by
  rw [show 256 = 2^8 by rfl, Nat.xor_mod_two_pow, broadcast]
  congr 1
  omega

theorem xor_high (n x k : Nat) (small : k < 256) :
    (x ^^^ broadcast k (n+1)) / 256 = x / 256 ^^^ broadcast k n := by
  rw [show 256 = 2^8 by rfl, Nat.xor_div_two_pow, broadcast]
  congr 1
  omega

theorem fast_eq (n x : Nat) : fast n x = scalar n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have test := byte_test ⟨x % 256, Nat.mod_lt _ (by decide)⟩
    have q := xor_low n x 34 (by decide)
    have s := xor_low n x 92 (by decide)
    have bq : x % 256 ^^^ 34 < 256 := Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (by decide)
    have bs : x % 256 ^^^ 92 < 256 := Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (by decide)
    simp only [mark,Nat.mod_mod,Nat.mod_eq_of_lt bq,Nat.mod_eq_of_lt bs] at test
    simp only [fast,trailing,scalar,mark,low _ _ 32 (by decide), low _ _ 1 (by decide),q,s,test.1]
    split
    · rfl
    · rename_i h
      obtain ⟨a,b,c⟩ := test.2 (Bool.eq_false_iff.mpr h)
      rw [high _ _ 32 (by decide) a, high _ _ 1 (by decide) (q.symm ▸ b : 1 ≤ (x ^^^ broadcast 34 (n+1)) % 256),
        high _ _ 1 (by decide) (s.symm ▸ c : 1 ≤ (x ^^^ broadcast 92 (n+1)) % 256),
        xor_high _ _ 34 (by decide),xor_high _ _ 92 (by decide)]
      exact congrArg (1 + ·) (ih _)

end Truco.SerdeChunk
