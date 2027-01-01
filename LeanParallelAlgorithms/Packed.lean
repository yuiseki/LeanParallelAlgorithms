/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# A map of a few states in one machine word

The values of a map of `n` states are written as the digits of one number.  With `9` states
and `4` bits for each this needs `36` bits.
-/

namespace ParallelAlgorithms

/-- Digit `i` of `x`. -/
def digit (B x i : ℕ) : ℕ := x / B ^ i % B

/-- The table `f` of `n` values as one number. -/
def pack (B n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.ofDigits B ((List.range n).map f)

theorem digit_ofDigits {B : ℕ} (l : List ℕ) (hl : ∀ x ∈ l, x < B) (i : ℕ) (hi : i < l.length) :
    digit B (Nat.ofDigits B l) i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hx : x < B := hl x (by simp)
    cases i with
    | zero => simp [digit, Nat.ofDigits_cons, Nat.mod_eq_of_lt hx]
    | succ i =>
      have := ih (fun y hy => hl y (by simp [hy])) i (by simpa using hi)
      rw [digit] at this ⊢
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.ofDigits_cons,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
      simpa using this

/-- Reading back what was packed. -/
theorem digit_pack {B n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < B) {i : ℕ} (hi : i < n) :
    digit B (pack B n f) i = f i := by
  rw [pack, digit_ofDigits _ (by simpa using hf) i (by simpa using hi)]; simp

theorem pack_lt {B n : ℕ} (hB : 1 < B) {f : ℕ → ℕ} (hf : ∀ i < n, f i < B) :
    pack B n f < B ^ n := by
  have := Nat.ofDigits_lt_base_pow_length hB (l := (List.range n).map f) (by simpa using hf)
  simpa [pack] using this

/-- Composition computed on packed tables: first `x`, then `y`. -/
def packComp (B n x y : ℕ) : ℕ := pack B n fun i => digit B y (digit B x i)

/-- **Packed composition is composition.** -/
theorem packComp_pack {B n : ℕ} (hn : n ≤ B) {f g : ℕ → ℕ} (hf : ∀ i < n, f i < n)
    (hg : ∀ i < n, g i < n) : packComp B n (pack B n f) (pack B n g) = pack B n (g ∘ f) := by
  have : ∀ i ∈ List.range n,
      digit B (pack B n g) (digit B (pack B n f) i) = (g ∘ f) i := fun i hi => by
    have hi := List.mem_range.1 hi
    rw [digit_pack (fun i h => (hf i h).trans_le hn) hi,
      digit_pack (fun i h => (hg i h).trans_le hn) (hf i hi)]
    rfl
  rw [packComp, pack, List.map_congr_left this, pack]

/-- The digit as a shift and a mask. -/
theorem digit_eq_shift (b x i : ℕ) : digit (2 ^ b) x i = (x >>> (b * i)) &&& (2 ^ b - 1) := by
  rw [digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

/-- Putting a digit above the ones already there: "or" is addition. -/
theorem or_shift (b i acc d : ℕ) (h : acc < 2 ^ (b * i)) :
    acc ||| (d <<< (b * i)) = acc + d * (2 ^ b) ^ i := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, pow_mul, add_comm]

end ParallelAlgorithms
