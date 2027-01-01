/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# The nearest earlier match

For every position find the last earlier position that passes a test.  Blocks of `B`
entries are summarised by their products, blocks of summaries again, and so on.  A whole
block can be skipped if the test turns products into "or".  `search_eq_some_iff` and
`search_eq_none_iff`: going up and then down through the levels finds exactly the nearest
match.
-/

namespace ParallelAlgorithms

/-- `j` is the last position before `i` that satisfies `P`. -/
def IsPrev (P : ℕ → Prop) (i j : ℕ) : Prop := j < i ∧ P j ∧ ∀ k, j < k → k < i → ¬ P k

theorem IsPrev.unique {P : ℕ → Prop} {i j j' : ℕ} (h : IsPrev P i j) (h' : IsPrev P i j') :
    j = j' := by
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact absurd h'.2.1 (h.2.2 _ hl h'.1)
  · exact hl
  · exact absurd h.2.1 (h'.2.2 _ hl h.1)

/-! ### When blocks can be skipped -/

section Law
variable {M : Type*} [Monoid M] {p : M → Bool} (law : ∀ a b, p (a * b) = (p a || p b))
include law

/-- A product passes the test if and only if one of its factors does. -/
theorem test_prod (l : List M) (hl : l ≠ []) : p l.prod = true ↔ ∃ x ∈ l, p x = true := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases h : l = []
    · simp [h]
    · simp [law, ih h]

/-- The neutral element fails the test, unless everything passes it. -/
theorem test_one (h : p 1 = true) (a : M) : p a = true := by
  have := law a 1; simpa [h] using this

end Law

/-! ### The search -/

/-- The last `c` in `lo, …, lo + n - 1` that passes the test. -/
def lastIn (p : ℕ → Bool) (lo : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if p (lo + n) then some (lo + n) else lastIn p lo n

theorem lastIn_none {p : ℕ → Bool} {lo n : ℕ} (h : lastIn p lo n = none) {k : ℕ} (h1 : lo ≤ k)
    (h2 : k < lo + n) : p k = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lastIn] at h
    split at h
    · simp at h
    · rename_i hp
      rcases Nat.lt_or_ge k (lo + n) with h3 | h3
      · exact ih h h3
      · obtain rfl : k = lo + n := by omega
        exact Bool.eq_false_iff.2 hp

theorem lastIn_some {p : ℕ → Bool} {lo n c : ℕ} (h : lastIn p lo n = some c) :
    lo ≤ c ∧ c < lo + n ∧ p c = true ∧ ∀ k, c < k → k < lo + n → p k = false := by
  induction n with
  | zero => simp [lastIn] at h
  | succ n ih =>
    rw [lastIn] at h
    split at h
    · obtain rfl : lo + n = c := by simpa using h
      exact ⟨by omega, by omega, ‹_›, fun k h1 h2 => by omega⟩
    · rename_i hp
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨h1, by omega, h3, fun k h5 h6 => ?_⟩
      rcases Nat.lt_or_ge k (lo + n) with h7 | h7
      · exact h4 k h5 h7
      · obtain rfl : k = lo + n := by omega
        exact Bool.eq_false_iff.2 hp

variable (B : ℕ) (test : ℕ → ℕ → Bool)

/-- Inside a block that contains a match, go down to the last one. -/
def descend : ℕ → ℕ → ℕ
  | 0, c => c
  | l + 1, c => match lastIn (test l) (c * B) B with
    | some c' => descend l c'
    | none => c * B

/-- Look at the earlier siblings of block `c` of level `l`; if none contains a match, go up.
The first argument bounds the number of levels. -/
def ascend : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | n + 1, l, c => match lastIn (test l) (c / B * B) (c % B) with
    | some c' => some (descend B test l c')
    | none => ascend n (l + 1) (c / B)

/-- The search from position `i` with `n` levels. -/
def search (n i : ℕ) : Option ℕ := ascend B test n 0 i

section
variable {B test}
variable (ht : ∀ l c, test (l + 1) c = true ↔ ∃ c', c' / B = c ∧ test l c' = true)
include ht

theorem test_iff (l c : ℕ) : test l c = true ↔ ∃ k, k / B ^ l = c ∧ test 0 k = true := by
  induction l generalizing c with
  | zero => simp
  | succ l ih =>
    simp only [ht, ih, pow_succ, ← Nat.div_div_eq_div_mul]
    constructor
    · rintro ⟨_, rfl, k, rfl, h⟩; exact ⟨k, rfl, h⟩
    · rintro ⟨k, rfl, h⟩; exact ⟨_, rfl, k, rfl, h⟩

theorem test_false {l k : ℕ} (h : test l (k / B ^ l) = false) : test 0 k = false := by
  by_contra hk
  have := (test_iff ht l (k / B ^ l)).2 ⟨k, rfl, by simpa using hk⟩
  simp [h] at this

theorem descend_spec (hB : 0 < B) (l c : ℕ) (h : test l c = true) :
    descend B test l c / B ^ l = c ∧ test 0 (descend B test l c) = true ∧
      ∀ k, descend B test l c < k → k / B ^ l = c → test 0 k = false := by
  induction l generalizing c with
  | zero => exact ⟨by simp [descend], h, fun k h1 h2 => by simp [descend] at h1 h2; omega⟩
  | succ l ih =>
    have mem : ∀ c', c' / B = c ↔ c * B ≤ c' ∧ c' < c * B + B := fun c' => by
      rw [Nat.div_eq_iff hB]; omega
    rw [descend]
    split
    · rename_i c' hc
      obtain ⟨h1, h2, h3, h4⟩ := lastIn_some hc
      obtain ⟨g1, g2, g3⟩ := ih c' h3
      refine ⟨?_, g2, fun k h5 h6 => ?_⟩
      · rw [pow_succ, ← Nat.div_div_eq_div_mul, g1, mem]; exact ⟨h1, h2⟩
      · rw [pow_succ, ← Nat.div_div_eq_div_mul, mem] at h6
        have h7 : c' ≤ k / B ^ l := g1 ▸ Nat.div_le_div_right h5.le
        rcases h7.eq_or_lt with h8 | h8
        · exact g3 k h5 h8.symm
        · exact test_false ht (h4 _ h8 h6.2)
    · rename_i hc
      obtain ⟨c', h1, h2⟩ := (ht l c).1 h
      have := lastIn_none hc ((mem c').1 h1).1 ((mem c').1 h1).2
      simp [h2] at this

theorem ascend_spec (hB : 0 < B) (i n l c : ℕ) (hc : c < B ^ n) (hi : c ≤ i / B ^ l)
    (hinv : ∀ k < i, c ≤ k / B ^ l → test 0 k = false) :
    (∀ j, ascend B test n l c = some j → IsPrev (test 0 · = true) i j) ∧
      (ascend B test n l c = none → ∀ k < i, test 0 k = false) := by
  induction n generalizing l c with
  | zero =>
    obtain rfl : c = 0 := by simpa using hc
    exact ⟨fun j h => by simp [ascend] at h, fun _ k hk => hinv k hk (Nat.zero_le _)⟩
  | succ n ih =>
    have hdm : c / B * B + c % B = c := Nat.div_add_mod' c B
    rw [ascend]
    split
    · rename_i c' h
      obtain ⟨-, h2, h3, h4⟩ := lastIn_some h
      obtain ⟨g1, g2, g3⟩ := descend_spec ht hB l c' h3
      refine ⟨?_, fun h => by simp at h⟩
      rintro j hj
      obtain rfl : descend B test l c' = j := by simpa using hj
      refine ⟨?_, g2, fun k h5 h6 => ?_⟩
      · by_contra hlt
        have := Nat.div_le_div_right (c := B ^ l) (not_lt.1 hlt)
        omega
      · have h7 : c' ≤ k / B ^ l := g1 ▸ Nat.div_le_div_right h5.le
        rw [Bool.not_eq_true]
        rcases h7.eq_or_lt with h8 | h8
        · exact g3 k h5 h8.symm
        · rcases Nat.lt_or_ge (k / B ^ l) c with h9 | h9
          · exact test_false ht (h4 _ h8 (by omega))
          · exact hinv k h6 h9
    · rename_i h
      refine ih (l + 1) (c / B) ?_ ?_ fun k hk h1 => ?_
      · rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]; exact hc
      · rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hi
      · rcases Nat.lt_or_ge (k / B ^ l) c with h9 | h9
        · refine test_false ht (lastIn_none h ?_ (by omega))
          rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
          exact (Nat.mul_le_mul_right B h1).trans (Nat.div_mul_le_self _ _)
        · exact hinv k hk h9

end

/-! ### Summaries by products -/

variable {M : Type*} [Monoid M]

/-- Level `0` holds the values, level `l + 1` the products of blocks of `B` entries. -/
def summary (v : ℕ → M) : ℕ → ℕ → M
  | 0, c => v c
  | l + 1, c => ((List.range B).map fun r => summary v l (c * B + r)).prod

variable {B} {p : M → Bool} (law : ∀ a b, p (a * b) = (p a || p b)) (hB : 0 < B) (v : ℕ → M)
include law hB

theorem test_summary (l c : ℕ) :
    p (summary B v (l + 1) c) = true ↔ ∃ c', c' / B = c ∧ p (summary B v l c') = true := by
  rw [summary, test_prod law _ (by simpa using hB.ne')]
  simp only [List.mem_map, List.mem_range, exists_exists_and_eq_and]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨_, by rw [Nat.div_eq_iff hB]; omega, h⟩
  · rintro ⟨c', rfl, h⟩
    exact ⟨c' % B, Nat.mod_lt _ hB, by rwa [Nat.div_add_mod']⟩

/-- **The search finds the nearest earlier match**, if `n` levels cover the position. -/
theorem search_eq_some_iff {n i : ℕ} (hi : i < B ^ n) (j : ℕ) :
    search B (fun l c => p (summary B v l c)) n i = some j ↔
      IsPrev (fun k => p (v k) = true) i j := by
  have H := ascend_spec (test := fun l c => p (summary B v l c)) (test_summary law hB v) hB
    i n 0 i hi (by simp) (fun k hk h => by simp at h; omega)
  refine ⟨H.1 j, fun h => ?_⟩
  cases hs : search B (fun l c => p (summary B v l c)) n i with
  | none => exact absurd h.2.1 (by simpa [summary] using H.2 hs j h.1)
  | some j' => rw [h.unique (H.1 j' hs)]

/-- It finds nothing exactly when there is nothing. -/
theorem search_eq_none_iff {n i : ℕ} (hi : i < B ^ n) :
    search B (fun l c => p (summary B v l c)) n i = none ↔ ∀ k < i, p (v k) = false := by
  have H := ascend_spec (test := fun l c => p (summary B v l c)) (test_summary law hB v) hB
    i n 0 i hi (by simp) (fun k hk h => by simp at h; omega)
  refine ⟨H.2, fun h => ?_⟩
  cases hs : search B (fun l c => p (summary B v l c)) n i with
  | none => rfl
  | some j => have := H.1 j hs; simp [summary, h j this.1, IsPrev] at this

end ParallelAlgorithms
