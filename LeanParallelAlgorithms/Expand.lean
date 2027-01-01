/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.ReduceOption
import Mathlib.Tactic

/-!
# Outputs of different sizes

Each element gives a list of its own length.  Count first, scan the counts, and every element
knows where to write (`getElem_flatMap`).  Afterwards empty places and repetitions are removed;
each place decides for itself by looking back to the last place that is not empty
(`flagged_eq_destutter`).
-/

namespace ParallelAlgorithms

/-- **Scatter.**  Output `s` of element `i` stands at the number of outputs of the elements
before `i`, plus `s`. -/
theorem getElem_flatMap {α β : Type*} (f : α → List β) (l : List α) (i : ℕ) (hi : i < l.length)
    (s : ℕ) (hs : s < (f l[i]).length) :
    (l.flatMap f)[((l.take i).map fun a => (f a).length).sum + s]? = some (f l[i])[s] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simp at hs; simp [List.getElem?_append_left, hs]
    | succ i =>
      have := ih i (by simpa using hi) (by simpa using hs)
      rw [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simpa using this

variable {α : Type*} [DecidableEq α]

/-- What place `j` keeps: its value, if it has one and the last value before is different. -/
def kept (l : List (Option α)) (j : ℕ) : Option α :=
  l[j]?.join.filter fun a => decide ((l.take j).reduceOption.getLast? ≠ some a)

theorem destutter'_concat (b a : α) (l : List α) :
    (l ++ [a]).destutter' (· ≠ ·) b =
      if (b :: l).getLast? = some a then l.destutter' (· ≠ ·) b
      else l.destutter' (· ≠ ·) b ++ [a] := by
  induction l generalizing b with
  | nil => by_cases h : b = a <;> simp [List.destutter', h]
  | cons c l ih =>
    by_cases h : b = c
    · subst h
      simp only [List.cons_append, List.destutter', ne_eq, not_true_eq_false, ite_false, ih]
      simp [List.getLast?_cons_cons]
    · simp only [List.cons_append, List.destutter', ne_eq, h, not_false_eq_true, ite_true, ih]
      rw [List.getLast?_cons_cons]
      split <;> simp

theorem destutter_concat (a : α) (l : List α) :
    (l ++ [a]).destutter (· ≠ ·) =
      if l.getLast? = some a then l.destutter (· ≠ ·) else l.destutter (· ≠ ·) ++ [a] := by
  cases l with
  | nil => simp [List.destutter]
  | cons b l => exact destutter'_concat b a l

/-- **Removing empty places and repetitions at the same time.**  The places that keep their
value give the values in order, each run of equal ones once. -/
theorem flagged_eq_destutter (l : List (Option α)) :
    (List.range l.length).filterMap (kept l) = l.reduceOption.destutter (· ≠ ·) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have h1 : (List.range l.length).filterMap (kept (l ++ [x])) =
        (List.range l.length).filterMap (kept l) := List.filterMap_congr fun j hj => by
      have hj := List.mem_range.1 hj
      rw [kept, kept, List.getElem?_append_left hj, List.take_append_of_le_length hj.le]
    have h2 : kept (l ++ [x]) l.length =
        x.filter fun a => decide (l.reduceOption.getLast? ≠ some a) := by simp [kept]
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append, h1, ih,
      List.reduceOption_append]
    cases x with
    | none => simp [h2]
    | some a =>
      rw [List.reduceOption_singleton, Option.toList_some, destutter_concat]
      by_cases h : l.reduceOption.getLast? = some a <;> simp [h2, h, Option.filter]

end ParallelAlgorithms
