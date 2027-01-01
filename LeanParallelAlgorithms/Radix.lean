/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Infix
import Mathlib.Tactic
import LeanParallelAlgorithms.Scan

/-!
# Compaction and radix sort

Both move elements to places that a scan of counts has computed.

* `getElem_filter`: an element that is kept goes to the place given by the number of kept
  elements before it, `offsets_eq` computes these numbers by a scan;
* `pairwise_radix`: splitting by the bits of the keys, lowest first, sorts by the keys and
  keeps the order of equal ones;
* `infix_iff`: who stands next to whom in a sorted list.
-/

namespace ParallelAlgorithms

variable {α : Type*}

/-- **Compaction.**  A kept element is found at the number of kept elements before it. -/
theorem getElem_filter (q : α → Bool) (l : List α) (i : ℕ) (hi : i < l.length)
    (h : q l[i] = true) : (l.filter q)[(l.take i).countP q]? = some l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simp at h; simp [h]
    | succ i =>
      have := ih i (by simpa using hi) (by simpa using h)
      by_cases hx : q x = true <;> simp [hx, this]

/-- The counts are an exclusive scan of flags (written multiplicatively). -/
theorem offsets_eq (q : α → Bool) (l : List α) (i : ℕ)
    (h : i < (exclScan 1 (l.map fun x => Multiplicative.ofAdd (q x).toNat)).length) :
    (exclScan 1 (l.map fun x => Multiplicative.ofAdd (q x).toNat))[i] =
      Multiplicative.ofAdd ((l.take i).countP q) := by
  rw [getElem_exclScan, one_mul, ← List.map_take]
  induction l.take i with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← ofAdd_add, List.countP_cons]
    cases q x <;> simp [add_comm]

/-- Elements failing the test first, then those passing it, each in the old order. -/
def split (q : α → Bool) (l : List α) : List α := l.filter (fun x => !q x) ++ l.filter q

theorem split_perm (q : α → Bool) (l : List α) : (split q l).Perm l := by
  have := List.filter_append_perm (fun x => !q x) l
  simpa [split] using this

/-- Radix sort on the lowest `k` bits of the keys. -/
def radix (key : α → ℕ) : ℕ → List α → List α
  | 0, l => l
  | k + 1, l => split (fun x => (key x).testBit k) (radix key k l)

theorem radix_perm (key : α → ℕ) (k : ℕ) (l : List α) : (radix key k l).Perm l := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (split_perm _ _).trans ih

theorem mod_two_pow_succ (x k : ℕ) :
    x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * (x.testBit k).toNat := by
  rw [pow_succ, Nat.mod_mul, Nat.toNat_testBit]

/-- First by the lowest `k` bits of the key, then by `R`. -/
def KeyLex (key : α → ℕ) (R : α → α → Prop) (k : ℕ) (a b : α) : Prop :=
  key a % 2 ^ k < key b % 2 ^ k ∨ key a % 2 ^ k = key b % 2 ^ k ∧ R a b

/-- **Radix sort sorts and is stable.** -/
theorem pairwise_radix (key : α → ℕ) {R : α → α → Prop} (k : ℕ) {l : List α}
    (h : l.Pairwise R) : (radix key k l).Pairwise (KeyLex key R k) := by
  induction k with
  | zero => exact h.imp fun h => Or.inr ⟨by simp [Nat.mod_one], h⟩
  | succ k ih =>
    have same : ∀ b : Bool, ((radix key k l).filter fun x => (key x).testBit k == b).Pairwise
        (KeyLex key R (k + 1)) := fun b => by
      rw [List.pairwise_filter]
      refine ih.imp fun {x y} h hx hy => ?_
      have hx : (key x).testBit k = b := by simpa using hx
      have hy : (key y).testBit k = b := by simpa using hy
      simp only [KeyLex, mod_two_pow_succ, hx, hy] at h ⊢
      rcases h with h | ⟨h, hr⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, hr⟩
    rw [radix, split, List.pairwise_append]
    refine ⟨by simpa using same false, by simpa using same true, fun x hx y hy => Or.inl ?_⟩
    have hx : (key x).testBit k = false := by simpa using (List.mem_filter.1 hx).2
    have hy : (key y).testBit k = true := (List.mem_filter.1 hy).2
    have := Nat.mod_lt (key x) (show 0 < 2 ^ k by positivity)
    simp only [mod_two_pow_succ, hx, hy, Bool.toNat_false, Bool.toNat_true]
    omega

/-- In a list sorted by a strict order, `a` and `b` stand next to each other if and only if
nothing in the list lies between them. -/
theorem infix_iff {r : α → α → Prop} (ht : ∀ a b c, r a b → r b c → r a c) (hi : ∀ a, ¬ r a a)
    {l : List α} (h : l.Pairwise r) (a b : α) :
    [a, b] <:+: l ↔ a ∈ l ∧ b ∈ l ∧ r a b ∧ ∀ c ∈ l, ¬ (r a c ∧ r c b) := by
  constructor
  · rintro ⟨s, t, rfl⟩
    have hab : r a b := by
      have := h.sublist (List.IsInfix.sublist ⟨s, t, rfl⟩ : [a, b].Sublist _)
      simpa using this
    simp only [List.pairwise_append] at h
    refine ⟨by simp, by simp, hab, fun c hc ⟨h1, h2⟩ => ?_⟩
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with hc | (rfl | rfl) | hc
    · exact hi _ (ht _ _ _ h1 (h.1.2.2 c hc a (by simp)))
    · exact hi _ h1
    · exact hi _ h2
    · exact hi _ (ht _ _ _ h2 (h.2.2 b (by simp) c hc))
  · rintro ⟨ha, hb, hab, hn⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have hp := List.pairwise_append.1 h
    have hbt : b ∈ t := by
      rcases List.mem_append.1 hb with h1 | h1
      · exact absurd (ht _ _ _ hab (hp.2.2 b h1 a (by simp))) (hi _)
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd hab (hi _)
        · exact h1
    cases t with
    | nil => simp at hbt
    | cons c t =>
      rcases List.mem_cons.1 hbt with rfl | h1
      · exact ⟨s, t, by simp⟩
      · have h2 := List.pairwise_cons.1 hp.2.1
        exact absurd ⟨h2.1 c (by simp), (List.pairwise_cons.1 h2.2).1 b h1⟩ (hn c (by simp))

end ParallelAlgorithms
