/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Scans

A scan gives the product of everything before each position (exclusive) or up to it
(inclusive).  Only associativity is used, so the list may be cut anywhere:

* `exclScan_flatten`: reduce every chunk, scan the results, and start each chunk with
  what the scan gave it;
* `Tree.value_eq`, `Tree.scan_eq`: any bracketing gives the same reduction and, going
  down again, the same scan; `exists_tree` gives one whose depth is logarithmic;
* `combine_of_folds`: a function of lists that can be computed from the left and from the
  right can be computed from the results on two parts (third homomorphism theorem).
-/

namespace ParallelAlgorithms

/-- Exclusive scan started at `a`: position `i` holds `a` times the product before `i`. -/
def exclScan {M : Type*} [Mul M] (a : M) : List M → List M
  | [] => []
  | x :: l => a :: exclScan (a * x) l

/-- Inclusive scan started at `a`: position `i` holds `a` times the product up to `i`. -/
def inclScan {M : Type*} [Mul M] (a : M) : List M → List M
  | [] => []
  | x :: l => (a * x) :: inclScan (a * x) l

section Mul
variable {M : Type*} [Mul M]

@[simp] theorem length_exclScan (a : M) (l : List M) : (exclScan a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [exclScan, ih]

@[simp] theorem length_inclScan (a : M) (l : List M) : (inclScan a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [inclScan, ih]

/-- A map that respects products may be applied before or after the scan. -/
theorem map_exclScan {N : Type*} [Mul N] (f : M → N) (hf : ∀ x y, f (x * y) = f x * f y)
    (a : M) (l : List M) : (exclScan a l).map f = exclScan (f a) (l.map f) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [exclScan, ih, hf]

end Mul

variable {M : Type*} [Monoid M]

theorem getElem_exclScan (a : M) (l : List M) (i : ℕ) (h : i < (exclScan a l).length) :
    (exclScan a l)[i] = a * (l.take i).prod := by
  induction l generalizing a i with
  | nil => simp [exclScan] at h
  | cons x l ih =>
    cases i with
    | zero => simp [exclScan]
    | succ i => simp [exclScan, ih, mul_assoc]

theorem getElem_inclScan (a : M) (l : List M) (i : ℕ) (h : i < (inclScan a l).length) :
    (inclScan a l)[i] = a * (l.take (i + 1)).prod := by
  induction l generalizing a i with
  | nil => simp [inclScan] at h
  | cons x l ih =>
    cases i with
    | zero => simp [inclScan]
    | succ i => simp [inclScan, ih, mul_assoc]

theorem exclScan_append (a : M) (u v : List M) :
    exclScan a (u ++ v) = exclScan a u ++ exclScan (a * u.prod) v := by
  induction u generalizing a with
  | nil => simp [exclScan]
  | cons x u ih => simp [exclScan, ih, mul_assoc]

/-- **Scan in chunks.**  Reduce each chunk, scan the reductions, and scan every chunk
starting from its entry.  The chunks may have any lengths. -/
theorem exclScan_flatten (a : M) (L : List (List M)) :
    exclScan a L.flatten =
      (List.zipWith exclScan (exclScan a (L.map List.prod)) L).flatten := by
  induction L generalizing a with
  | nil => rfl
  | cons c L ih => simp [exclScan, exclScan_append, ih]

/-- A way of bracketing a nonempty list. -/
inductive Tree (M : Type*)
  | leaf (x : M)
  | node (l r : Tree M)

namespace Tree

/-- The bracketed elements in order. -/
def toList {M : Type*} : Tree M → List M
  | leaf x => [x]
  | node l r => l.toList ++ r.toList

/-- The number of rounds when independent products are taken at the same time. -/
def depth {M : Type*} : Tree M → ℕ
  | leaf _ => 0
  | node l r => max l.depth r.depth + 1

/-- The number of products. -/
def work {M : Type*} : Tree M → ℕ
  | leaf _ => 0
  | node l r => l.work + r.work + 1

/-- The reduction along the tree (up-sweep). -/
def value : Tree M → M
  | leaf x => x
  | node l r => l.value * r.value

/-- The scan along the tree (down-sweep): the right part starts after the left one. -/
def scan (a : M) : Tree M → List M
  | leaf _ => [a]
  | node l r => l.scan a ++ r.scan (a * l.value)

/-- Every bracketing gives the same reduction. -/
theorem value_eq (t : Tree M) : t.value = t.toList.prod := by
  induction t with
  | leaf x => simp [value, toList]
  | node l r hl hr => simp [value, toList, hl, hr]

/-- Every bracketing gives the same scan. -/
theorem scan_eq (a : M) (t : Tree M) : t.scan a = exclScan a t.toList := by
  induction t generalizing a with
  | leaf x => rfl
  | node l r hl hr => simp [scan, toList, hl, hr, exclScan_append, value_eq]

/-- No bracketing needs more products than the sequential one. -/
theorem work_add_one {M : Type*} (t : Tree M) : t.work + 1 = t.toList.length := by
  induction t with
  | leaf x => rfl
  | node l r hl hr => simp only [work, toList, List.length_append]; omega

theorem length_le {M : Type*} (t : Tree M) : t.toList.length ≤ 2 ^ t.depth := by
  induction t with
  | leaf x => simp [toList, depth]
  | node l r hl hr =>
    have h1 := Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_left l.depth r.depth)
    have h2 := Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_right l.depth r.depth)
    simp only [toList, depth, List.length_append, pow_succ]
    omega

theorem exists_tree_pow {M : Type*} (k : ℕ) (l : List M) (h0 : l ≠ []) (h : l.length ≤ 2 ^ k) :
    ∃ t : Tree M, t.toList = l ∧ t.depth ≤ k := by
  induction k generalizing l with
  | zero =>
    obtain ⟨x, rfl⟩ : ∃ x, l = [x] := List.length_eq_one_iff.1 (by
      have := List.length_pos_iff.2 h0
      simp at h; omega)
    exact ⟨leaf x, rfl, le_rfl⟩
  | succ k ih =>
    by_cases hk : l.length ≤ 2 ^ k
    · obtain ⟨t, h1, h2⟩ := ih l h0 hk
      exact ⟨t, h1, h2.trans k.le_succ⟩
    · have hp : 0 < 2 ^ k := by positivity
      rw [pow_succ] at h
      obtain ⟨t, h1, h2⟩ := ih (l.take (2 ^ k))
        (by rw [← List.length_pos_iff, List.length_take]; omega) (by simp)
      obtain ⟨s, h3, h4⟩ := ih (l.drop (2 ^ k))
        (by rw [← List.length_pos_iff, List.length_drop]; omega)
        (by rw [List.length_drop]; omega)
      exact ⟨node t s, by simp [toList, h1, h3], by simp [depth, h2, h4]⟩

/-- `⌈log₂ n⌉` rounds are enough for `n` elements, and by `length_le` necessary. -/
theorem exists_tree {M : Type*} (l : List M) (h0 : l ≠ []) :
    ∃ t : Tree M, t.toList = l ∧ t.depth = Nat.clog 2 l.length := by
  obtain ⟨t, h1, h2⟩ := exists_tree_pow _ l h0 (Nat.le_pow_clog (by norm_num) l.length)
  refine ⟨t, h1, le_antisymm h2 (Nat.clog_le_of_le_pow ?_)⟩
  rw [← h1]; exact t.length_le

end Tree

/-- **Third homomorphism theorem.**  If `h` can be computed element by element from the
left and also from the right, then `h (u ++ v)` is determined by `h u` and `h v`. -/
theorem combine_of_folds {α β : Type*} (h : List α → β) (l : β → α → β) (r : α → β → β)
    (hl : ∀ u x, h (u ++ [x]) = l (h u) x) (hr : ∀ x u, h (x :: u) = r x (h u)) :
    ∃ c : β → β → β, ∀ u v, h (u ++ v) = c (h u) (h v) := by
  have left : ∀ u u' v, h u = h u' → h (u ++ v) = h (u' ++ v) := by
    intro u u' v e
    induction v using List.reverseRecOn with
    | nil => simpa using e
    | append_singleton v x ih => rw [← List.append_assoc, ← List.append_assoc, hl, hl, ih]
  have right : ∀ u v v', h v = h v' → h (u ++ v) = h (u ++ v') := by
    intro u v v' e
    induction u with
    | nil => simpa using e
    | cons x u ih => rw [List.cons_append, List.cons_append, hr, hr, ih]
  classical
  have : Nonempty β := ⟨h []⟩
  let g : β → List α := Function.invFun h
  have hg : ∀ u, h (g (h u)) = h u := fun u => Function.invFun_eq ⟨u, rfl⟩
  exact ⟨fun a b => h (g a ++ g b), fun u v =>
    (left _ _ _ (hg u).symm).trans (right _ _ _ (hg v).symm)⟩

end ParallelAlgorithms
