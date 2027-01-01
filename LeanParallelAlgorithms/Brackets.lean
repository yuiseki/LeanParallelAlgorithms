/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Enumerative.DyckWord
import LeanParallelAlgorithms.Scan

/-!
# Brackets of one kind

What is left of a word after cancelling `()` is a number of closing brackets followed by a
number of opening ones.  Such pairs form a monoid (the bicyclic monoid), and it is a monoid
of maps of the stack height (`act_mul`, `act_injective`).  A word is balanced if and only if
its product is `1` (`prod_eq_one_iff`).
-/

namespace ParallelAlgorithms

/-- `closes` unmatched closing brackets followed by `opens` unmatched opening ones. -/
@[ext] structure Unmatched where
  closes : ℕ
  opens : ℕ
deriving DecidableEq, Repr

namespace Unmatched

instance : One Unmatched := ⟨⟨0, 0⟩⟩

instance : Mul Unmatched :=
  ⟨fun l r => ⟨l.closes + (r.closes - min l.opens r.closes),
    (l.opens - min l.opens r.closes) + r.opens⟩⟩

@[simp] theorem one_closes : (1 : Unmatched).closes = 0 := rfl
@[simp] theorem one_opens : (1 : Unmatched).opens = 0 := rfl

theorem mul_closes (l r : Unmatched) :
    (l * r).closes = l.closes + (r.closes - min l.opens r.closes) := rfl

theorem mul_opens (l r : Unmatched) :
    (l * r).opens = (l.opens - min l.opens r.closes) + r.opens := rfl

/-- The effect on a stack height; closing an empty stack does nothing. -/
def act (p : Unmatched) (h : ℕ) : ℕ := (h - p.closes) + p.opens

/-- **The product is composition of maps.** -/
theorem act_mul (l r : Unmatched) : act (l * r) = act r ∘ act l := by
  funext h; simp only [act, mul_closes, mul_opens, Function.comp]; omega

/-- Different pairs are different maps. -/
theorem act_injective : Function.Injective act := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h (a + c)
  simp only [act] at h0 h1
  ext <;> simp only <;> omega

instance : Monoid Unmatched where
  mul_assoc a b c := act_injective (by simp only [act_mul, Function.comp_assoc])
  one_mul a := by ext <;> simp [mul_closes, mul_opens]
  mul_one a := by ext <;> simp [mul_closes, mul_opens]

end Unmatched

open DyckStep

/-- A bracket as an element of the monoid. -/
def bracket : DyckStep → Unmatched
  | U => ⟨0, 1⟩
  | D => ⟨1, 0⟩

theorem balance (w : List DyckStep) :
    w.count D + (w.map bracket).prod.opens = w.count U + (w.map bracket).prod.closes := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;>
      simp [bracket, Unmatched.mul_closes, Unmatched.mul_opens] <;> omega

/-- The number of unmatched closing brackets is the largest excess of closing brackets over
all beginnings of the word. -/
theorem closes_le_iff (w : List DyckStep) (k : ℕ) :
    (w.map bracket).prod.closes ≤ k ↔
      ∀ i, (w.take i).count D ≤ (w.take i).count U + k := by
  induction w generalizing k with
  | nil => simp
  | cons x w ih =>
    have key : ∀ P : ℕ → Prop, (∀ i, P i) ↔ P 0 ∧ ∀ i, P (i + 1) := fun P =>
      ⟨fun h => ⟨h 0, fun i => h _⟩, fun h i => by cases i; exacts [h.1, h.2 _]⟩
    rw [key]
    cases x with
    | U =>
      have := ih (k + 1)
      simp only [List.map_cons, List.prod_cons, bracket, Unmatched.mul_closes, List.take_zero,
        List.take_succ_cons, List.count_nil]
      simp only [List.count_cons_self, List.count_cons_of_ne (show U ≠ D by decide)]
      constructor
      · intro h
        refine ⟨by omega, fun i => ?_⟩
        have := this.1 (by omega) i
        omega
      · rintro ⟨-, h⟩
        have := this.2 fun i => by have := h i; omega
        omega
    | D =>
      simp only [List.map_cons, List.prod_cons, bracket, Unmatched.mul_closes, List.take_zero,
        List.take_succ_cons, List.count_nil]
      simp only [List.count_cons_self, List.count_cons_of_ne (show D ≠ U by decide)]
      constructor
      · intro h
        refine ⟨by omega, fun i => ?_⟩
        have := (ih (k - 1)).1 (by omega) i
        omega
      · rintro ⟨-, h⟩
        have h0 := h 0
        simp at h0
        have := (ih (k - 1)).2 fun i => by have := h i; omega
        omega

/-- **Checking brackets by one reduction.**  The product is `1` exactly for the balanced
words (the Dyck words of Mathlib). -/
theorem prod_eq_one_iff (w : List DyckStep) :
    (w.map bracket).prod = 1 ↔ ∃ p : DyckWord, p.toList = w := by
  have hb := balance w
  constructor
  · intro h
    rw [h] at hb
    exact ⟨⟨w, by simpa using hb.symm, fun i => by
      simpa using (closes_le_iff w 0).1 (by simp [h]) i⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    have h1 : (p.toList.map bracket).prod.closes ≤ 0 :=
      (closes_le_iff _ 0).2 fun i => by simpa using p.count_D_le_count_U i
    have h2 := p.count_U_eq_count_D
    ext <;> simp <;> omega

/-- Other symbols count as `1` and may stay in the word. -/
theorem prod_other (w : List (Option DyckStep)) :
    (w.map fun x => x.elim 1 bracket).prod = ((w.filterMap id).map bracket).prod := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [ih]

end ParallelAlgorithms
