/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanParallelAlgorithms.Brackets
import LeanParallelAlgorithms.FindPrevious
import LeanParallelAlgorithms.Radix

/-!
# Partners of brackets from depths

`height w i` is the number of brackets open before position `i`, a scan.  Two facts turn
depths into structure.

* Partners (`adjacent_iff_partner`): sort the positions by depth, keeping the order of equal
  ones.  An opening and a closing bracket of the same depth stand next to each other if and
  only if they belong together.
* Parents (`isPrev_iff_parent`): the nearest earlier position of smaller depth is the
  bracket that encloses the position directly.
-/

namespace ParallelAlgorithms

open DyckStep

/-- Opening minus closing brackets before position `i`. -/
def height (w : List DyckStep) (i : ℕ) : ℤ := (w.take i).count U - (w.take i).count D

theorem height_succ (w : List DyckStep) (i : ℕ) (hi : i < w.length) :
    height w (i + 1) = height w i + if w[i] = U then 1 else -1 := by
  rw [height, height, List.take_succ_eq_append_getElem hi, List.count_append, List.count_append]
  cases w[i] <;> simp <;> omega

theorem height_up {w : List DyckStep} {i : ℕ} (h : w[i]? = some U) :
    height w (i + 1) = height w i + 1 := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  simp [height_succ w i hi, h]

theorem height_down {w : List DyckStep} {i : ℕ} (h : w[i]? = some D) :
    height w (i + 1) = height w i - 1 := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  simp [height_succ w i hi, h]; omega

/-- The bracket at `j` closes the one at `i`: the depth comes back for the first time. -/
structure Partner (w : List DyckStep) (i j : ℕ) : Prop where
  lt : i < j
  opens : w[i]? = some U
  closes : w[j]? = some D
  back : height w (j + 1) = height w i
  inside : ∀ k, i < k → k ≤ j → height w i < height w k

/-- The same said with words: what stands between partners is balanced. -/
theorem partner_iff_balanced (w : List DyckStep) (i j : ℕ) :
    Partner w i j ↔ i < j ∧ w[i]? = some U ∧ w[j]? = some D ∧
      ∃ p : DyckWord, p.toList = (w.take j).drop (i + 1) := by
  have sub : ∀ m, i + 1 + m ≤ j → ∀ x : DyckStep, (w.take (i + 1 + m)).count x =
      (w.take (i + 1)).count x + (((w.take j).drop (i + 1)).take m).count x := fun m hm x => by
    rw [List.take_add, List.count_append, List.drop_take, List.take_take,
      min_eq_left (by omega)]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have up := height_up h2
    have down := height_down h3
    have all : ∀ m, i + 1 + m ≤ j → (((w.take j).drop (i + 1)).take m).count D ≤
        (((w.take j).drop (i + 1)).take m).count U := fun m hm => by
      have a := sub m hm U
      have b := sub m hm D
      have c := h5 (i + 1 + m) (by omega) hm
      simp only [height] at *
      omega
    have len : ((w.take j).drop (i + 1)).length ≤ j - (i + 1) := by simp; omega
    have full : ((w.take j).drop (i + 1)).take (j - (i + 1)) = (w.take j).drop (i + 1) :=
      List.take_of_length_le len
    refine ⟨h1, h2, h3, ⟨(w.take j).drop (i + 1), ?_, fun m => ?_⟩, rfl⟩
    · have a := sub (j - (i + 1)) (by omega) U
      have b := sub (j - (i + 1)) (by omega) D
      rw [full, show i + 1 + (j - (i + 1)) = j by omega] at a b
      simp only [height] at *
      omega
    · rcases Nat.le_total (i + 1 + m) j with hm | hm
      · exact all m hm
      · rw [List.take_of_length_le (by omega), ← full]
        exact all _ (by omega)
  · rintro ⟨h1, h2, h3, p, hp⟩
    have up := height_up h2
    have down := height_down h3
    have len : ((w.take j).drop (i + 1)).length ≤ j - (i + 1) := by simp; omega
    have hj : height w j = height w (i + 1) := by
      have a := sub (j - (i + 1)) (by omega) U
      have b := sub (j - (i + 1)) (by omega) D
      have c := p.count_U_eq_count_D
      rw [hp] at c
      rw [List.take_of_length_le len, show i + 1 + (j - (i + 1)) = j by omega] at a b
      simp only [height]; omega
    refine ⟨h1, h2, h3, by omega, fun k h4 h5 => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ k from h4)
    have a := sub m h5 U
    have b := sub m h5 D
    have c := p.count_D_le_count_U m
    rw [hp] at c
    simp only [height] at *
    omega

theorem Partner.unique {w : List DyckStep} {i j j' : ℕ} (h : Partner w i j)
    (h' : Partner w i j') : j = j' := by
  rcases lt_trichotomy j j' with hl | hl | hl
  · have := h'.inside (j + 1) (by have := h.lt; omega) hl; have := h.back; omega
  · exact hl
  · have := h.inside (j' + 1) (by have := h'.lt; omega) hl; have := h'.back; omega

/-! ### Partners by sorting -/

/-- The depth of a bracket: an opening one and its partner get the same. -/
def level (w : List DyckStep) (i : ℕ) : ℤ := min (height w i) (height w (i + 1))

/-- The depth cut off at `0`, used as the key for sorting. -/
def sortKey (w : List DyckStep) (i : ℕ) : ℕ := (level w i).toNat

theorem step_cases (w : List DyckStep) {k : ℕ} (hk : k < w.length) :
    height w (k + 1) = height w k + 1 ∨ height w (k + 1) = height w k - 1 := by
  rw [height_succ w k hk]; split <;> omega

/-- Walking up from height `≤ m` to height `> m` there is an opening bracket of level `m`. -/
theorem cross_up (w : List DyckStep) (m : ℤ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (h1 : height w a ≤ m) (h2 : m < height w b) : ∃ k, a ≤ k ∧ k < b ∧ level w k = m := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    rcases lt_or_ge m (height w b) with h | h
    · obtain ⟨k, g1, g2, g3⟩ := ih (by omega) h; exact ⟨k, g1, by omega, g3⟩
    · exact ⟨b, hab, by omega, by have := step_cases w hb; simp only [level]; omega⟩

/-- Walking down from height `> m` to height `≤ m` there is a closing one of level `m`. -/
theorem cross_down (w : List DyckStep) (m : ℤ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (h1 : m < height w a) (h2 : height w b ≤ m) : ∃ k, a ≤ k ∧ k < b ∧ level w k = m := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    rcases le_or_gt (height w b) m with h | h
    · obtain ⟨k, g1, g2, g3⟩ := ih (by omega) h; exact ⟨k, g1, by omega, g3⟩
    · exact ⟨b, hab, by omega, by have := step_cases w hb; simp only [level]; omega⟩

/-- **No false partners**, even in words that are not balanced: an opening and a closing
bracket with the same key and no such key between them belong together. -/
theorem partner_of_sortKey {w : List DyckStep} {i j : ℕ} (hij : i < j) (hi : w[i]? = some U)
    (hj : w[j]? = some D) (he : sortKey w i = sortKey w j)
    (hn : ∀ k, i < k → k < j → sortKey w k ≠ sortKey w i) : Partner w i j := by
  have up := height_up hi
  have down := height_down hj
  have hl : j < w.length := (List.getElem?_eq_some_iff.1 hj).1
  have li : level w i = height w i := by simp only [level]; omega
  have lj : level w j = height w (j + 1) := by simp only [level]; omega
  have none : ∀ m, m = level w i ∨ m = level w j → ¬ ∃ k, i + 1 ≤ k ∧ k < j ∧ level w k = m := by
    rintro m hm ⟨k, h1, h2, rfl⟩
    refine hn k h1 h2 ?_
    rcases hm with h | h
    · simp [sortKey, h]
    · rw [he]; simp [sortKey, h]
  have back : height w (j + 1) = height w i := by
    rcases lt_trichotomy (level w i) (level w j) with h | h | h
    · exact absurd (cross_up w (level w j) (show i + 1 ≤ j from hij) hl.le (by omega)
        (by omega)) (none _ (Or.inr rfl))
    · omega
    · exact absurd (cross_down w (level w i) (show i + 1 ≤ j from hij) hl.le (by omega)
        (by omega)) (none _ (Or.inl rfl))
  refine ⟨hij, hi, hj, back, fun k h1 h2 => ?_⟩
  by_contra h
  obtain ⟨k', g1, g2, g3⟩ := cross_down w (level w i) (show i + 1 ≤ k from h1) (by omega)
    (by omega) (by omega)
  exact none _ (Or.inl rfl) ⟨k', g1, by omega, g3⟩

/-- Partners have the same key, and if the depth at the opening bracket is not negative, no
bracket between them has it. -/
theorem Partner.sortKey_eq {w : List DyckStep} {i j : ℕ} (h : Partner w i j) :
    sortKey w i = sortKey w j ∧
      (0 ≤ height w i → ∀ k, i < k → k < j → sortKey w k ≠ sortKey w i) := by
  have up := height_up h.opens
  have down := height_down h.closes
  have back := h.back
  constructor
  · simp only [sortKey, level]; omega
  · intro h0 k h1 h2
    have := h.inside k h1 h2.le
    have := h.inside (k + 1) (by omega) h2
    simp only [sortKey, level]; omega

/-- **Partners by sorting.**  Sort all positions by depth with a stable radix sort.  If no
depth is negative, neighbours of the same depth, the first opening and the second closing,
are exactly the partners. -/
theorem adjacent_iff_partner (w : List DyckStep) (K : ℕ) (hK : ∀ i < w.length, sortKey w i < 2 ^ K)
    (h0 : ∀ i, 0 ≤ height w i) (i j : ℕ) :
    ([i, j] <:+: radix (sortKey w) K (List.range w.length) ∧ sortKey w i = sortKey w j ∧
      w[i]? = some U ∧ w[j]? = some D) ↔ Partner w i j := by
  have mem : ∀ k, k ∈ radix (sortKey w) K (List.range w.length) ↔ k < w.length := fun k => by
    rw [(radix_perm _ _ _).mem_iff, List.mem_range]
  have hs := pairwise_radix (sortKey w) K (List.pairwise_lt_range (n := w.length))
  have adj := infix_iff (r := KeyLex (sortKey w) (· < ·) K)
    (fun a b c h1 h2 => by simp only [KeyLex] at *; omega)
    (fun a h => by simp only [KeyLex] at h; omega) hs i j
  have lex : ∀ a < w.length, ∀ b < w.length, KeyLex (sortKey w) (· < ·) K a b ↔
      sortKey w a < sortKey w b ∨ sortKey w a = sortKey w b ∧ a < b := fun a ha b hb => by
    rw [KeyLex, Nat.mod_eq_of_lt (hK a ha), Nat.mod_eq_of_lt (hK b hb)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨hi, hj, h5, h6⟩ := adj.1 h1
    rw [mem] at hi hj
    rw [lex i hi j hj] at h5
    refine partner_of_sortKey (by omega) h3 h4 h2 fun k hk1 hk2 hk => ?_
    have hk3 : k < w.length := by omega
    exact h6 k ((mem k).2 hk3) ⟨(lex i hi k hk3).2 (by omega), (lex k hk3 j hj).2 (by omega)⟩
  · intro h
    have hj : j < w.length := (List.getElem?_eq_some_iff.1 h.closes).1
    have hi : i < w.length := h.lt.trans hj
    obtain ⟨h1, h2⟩ := h.sortKey_eq
    refine ⟨adj.2 ⟨(mem i).2 hi, (mem j).2 hj, (lex i hi j hj).2 (Or.inr ⟨h1, h.lt⟩),
      fun k hk ⟨h3, h4⟩ => ?_⟩, h1, h.opens, h.closes⟩
    have hk := (mem k).1 hk
    rw [lex i hi k hk] at h3
    rw [lex k hk j hj] at h4
    exact h2 (h0 i) k (by omega) (by omega) (by omega)

/-! ### Parents by searching -/

/-- **Parents.**  `h` is the depth before each token and grows by at most one per token.  The
nearest earlier position of smaller depth is the token that raised the depth by one and has
stayed open since. -/
theorem isPrev_iff_parent (h : ℕ → ℤ) (hs : ∀ k, h (k + 1) ≤ h k + 1) (i j : ℕ) :
    IsPrev (fun k => h k < h i) i j ↔
      j < i ∧ h (j + 1) = h j + 1 ∧ h i = h j + 1 ∧ ∀ k, j < k → k ≤ i → h j < h k := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : ∀ k, j < k → k ≤ i → h i ≤ h k := fun k g1 g2 => by
      rcases g2.eq_or_lt with rfl | g2
      · exact le_rfl
      · exact not_lt.1 (h3 k g1 g2)
    have h5 := h4 (j + 1) (by omega) h1
    have h6 := hs j
    exact ⟨h1, by omega, by omega, fun k g1 g2 => by have := h4 k g1 g2; omega⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨h1, by omega, fun k g1 g2 => by have := h4 k g1 g2.le; omega⟩

end ParallelAlgorithms
