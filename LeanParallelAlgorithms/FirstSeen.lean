/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Numbering values in the order in which they are first seen

A table that gives each new value the next number looks sequential: every step reads the table
that the steps before have made.  But the table is the list of first occurrences, and

* tables of two parts combine into the table of the whole (`firstSeen_append`), associatively
  (`join_assoc`), so parts can be numbered at the same time and repetitions inside a part removed
  beforehand (`firstSeen_flatten`);
* without combining tables, each position decides for itself whether it is a first one, looking
  only at values with the same hash (`isFirst_iff_shard`), and a scan over these flags gives the
  numbers (`idxOf_firstSeen`) and, for contents of different sizes, the offsets (`offset_eq`);
* choosing some of the values and numbering can be exchanged (`firstSeen_filter`);
* numbering again what a numbering refers to forgets the first numbering
  (`firstSeen_map_firstSeen`, `firstSeen_lookup`).
-/

namespace ParallelAlgorithms

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- One step of the sequential table. -/
def note (t : List α) (a : α) : List α := if a ∈ t then t else t ++ [a]

/-- The values of a list, each once, in the order in which they are first seen. -/
def firstSeen (l : List α) : List α := l.foldl note []

/-- The table of two parts from the tables of each. -/
def join (s t : List α) : List α := s ++ t.filter (· ∉ s)

@[simp] theorem firstSeen_nil : firstSeen ([] : List α) = [] := rfl

theorem firstSeen_concat (l : List α) (a : α) :
    firstSeen (l ++ [a]) = note (firstSeen l) a := by simp [firstSeen]

@[simp] theorem mem_firstSeen {l : List α} {a : α} : a ∈ firstSeen l ↔ a ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [firstSeen_concat, note, List.mem_append, List.mem_singleton]
    split_ifs with h
    · refine ⟨fun h' => Or.inl (ih.1 h'), fun h' => h'.elim ih.2 fun e => e ▸ h⟩
    · rw [List.mem_append, List.mem_singleton, ih]

theorem nodup_firstSeen (l : List α) : (firstSeen l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [firstSeen_concat, note]
    split_ifs with h
    · exact ih
    · exact List.nodup_append.2 ⟨ih, by simp, by rintro x hx y hy rfl; simp at hy; exact h (hy ▸ hx)⟩

/-- **Tables combine.** -/
theorem firstSeen_append (u v : List α) :
    firstSeen (u ++ v) = join (firstSeen u) (firstSeen v) := by
  induction v using List.reverseRecOn with
  | nil => simp [join]
  | append_singleton v a ih =>
    rw [← List.append_assoc, firstSeen_concat, ih, firstSeen_concat, join, join, note, note]
    by_cases hv : a ∈ v <;> by_cases hu : a ∈ u <;> simp [hv, hu, List.filter_append]

theorem join_assoc (s t r : List α) : join (join s t) r = join s (join t r) := by
  simp only [join, List.filter_append, List.append_assoc, List.filter_filter]
  congr 2
  refine List.filter_congr fun a _ => ?_
  by_cases h : a ∈ s <;> by_cases h' : a ∈ t <;> simp [h, h']

theorem firstSeen_eq_self {l : List α} (h : l.Nodup) : firstSeen l = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have h' := List.nodup_append.1 h
    rw [firstSeen_concat, ih h'.1, note, ite_eq_right_of_eq_false]
    exact eq_false fun ha => h'.2.2 a ha a (by simp) rfl

/-- **Repetitions inside each part can be removed first**, in all parts at the same time. -/
theorem firstSeen_flatten (L : List (List α)) :
    firstSeen L.flatten = firstSeen (L.map firstSeen).flatten := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, firstSeen_append, firstSeen_append,
      ih, firstSeen_eq_self (nodup_firstSeen u)]

/-! ### Without combining tables -/

/-- Position `i` is the first with its value. -/
def IsFirst (l : List α) (i : ℕ) : Prop := ∃ h : i < l.length, l[i] ∉ l.take i

omit [DecidableEq α] in
/-- Only values with the same hash have to be looked at: the shards are independent. -/
theorem isFirst_iff_shard {κ : Type*} [DecidableEq κ] (hash : α → κ) (l : List α) (i : ℕ)
    (h : i < l.length) :
    IsFirst l i ↔ l[i] ∉ (l.take i).filter fun b => hash b = hash l[i] := by
  simp [IsFirst, h]

/-- The table splits at the first place of each value. -/
theorem firstSeen_split {l : List α} {a : α} (ha : a ∈ l) :
    ∃ r, firstSeen l = firstSeen (l.take (l.idxOf a)) ++ a :: r := by
  have hi := List.idxOf_lt_length_of_mem ha
  have hn : a ∉ l.take (l.idxOf a) := fun h => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    rw [List.length_take] at hj
    rw [List.getElem_take] at e
    have hj' : j < l.idxOf a := by omega
    exact absurd e (by simpa using List.not_of_lt_findIdx hj')
  have e : l = l.take (l.idxOf a) ++ ([a] ++ l.drop (l.idxOf a + 1)) := by
    conv_lhs => rw [← List.take_append_drop (l.idxOf a) l, List.drop_eq_getElem_cons hi]
    simp
  refine ⟨(firstSeen (l.drop (l.idxOf a + 1))).filter
    (· ∉ firstSeen (l.take (l.idxOf a)) ++ [a]), ?_⟩
  conv_lhs => rw [e]
  rw [← List.append_assoc, firstSeen_append, firstSeen_concat, note,
    ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hn)), join]
  simp

/-- **The number of a value** is the number of first places before its own. -/
theorem idxOf_firstSeen {l : List α} {a : α} (ha : a ∈ l) :
    (firstSeen l).idxOf a = (firstSeen (l.take (l.idxOf a))).length := by
  obtain ⟨r, hr⟩ := firstSeen_split ha
  have hn := nodup_firstSeen l
  rw [hr] at hn ⊢
  have : a ∉ firstSeen (l.take (l.idxOf a)) := fun h =>
    (List.nodup_append.1 hn).2.2 a h a (by simp) rfl
  rw [List.idxOf_append_of_notMem this]
  simp

/-- **The offset of a content** stored once: the sizes of the contents first seen before. -/
theorem offset_eq {l : List α} {a : α} (ha : a ∈ l) (size : α → ℕ) :
    (((firstSeen l).take ((firstSeen l).idxOf a)).map size).sum =
      ((firstSeen (l.take (l.idxOf a))).map size).sum := by
  obtain ⟨r, hr⟩ := firstSeen_split ha
  rw [idxOf_firstSeen ha, hr, List.take_left]

open Classical in
/-- The sum over the table is a scan over the flags of the positions. -/
theorem sum_firstSeen (l : List α) (size : α → ℕ) (i : ℕ) (hi : i ≤ l.length) :
    ((firstSeen (l.take i)).map size).sum =
      ∑ j ∈ Finset.range i, if h : IsFirst l j then size (l[j]'h.1) else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < l.length := hi
    rw [Finset.sum_range_succ, ← ih hi'.le, List.take_succ_eq_append_getElem hi',
      firstSeen_concat, note]
    by_cases h : l[i] ∈ l.take i
    · have : ¬ IsFirst l i := fun ⟨_, h'⟩ => h' h
      simp [h, this]
    · have : IsFirst l i := ⟨hi', h⟩
      simp [h, this]

/-! ### Numbering again -/

/-- Values may be numbered before they are mapped: the numbering of the images is the same. -/
theorem firstSeen_map_firstSeen (f : α → β) (l : List α) :
    firstSeen ((firstSeen l).map f) = firstSeen (l.map f) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [firstSeen_concat, note, List.map_append, List.map_singleton, firstSeen_concat, ← ih]
    split_ifs with h
    · rw [note, ite_eq_left_of_eq_true]
      exact eq_true (by simpa using ⟨a, by simpa using h, rfl⟩)
    · rw [List.map_append, List.map_singleton, firstSeen_concat]

/-- **Which numbers were used before does not matter.**  Two systems of references to the same
values, whatever their numbers and even with several numbers for one value, give the same table
in the end. -/
theorem firstSeen_lookup {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (r : List ι) (s : List κ)
    (f : ι → α) (g : κ → α) (h : r.map f = s.map g) :
    firstSeen ((firstSeen r).map f) = firstSeen ((firstSeen s).map g) := by
  rw [firstSeen_map_firstSeen, firstSeen_map_firstSeen, h]

/-- **A part has an order of its own.**  The numbering of a part of the values (`q`) is the
numbering of the whole, restricted, if `q` looks at the value only.  If a part is chosen by where
the values stand, it is not (`Examples.number_order_depends`). -/
theorem firstSeen_filter (q : α → Bool) (l : List α) :
    firstSeen (l.filter q) = (firstSeen l).filter q := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [firstSeen_concat, List.filter_append]
    by_cases hq : q a
    · rw [List.filter_singleton, hq, Bool.cond_true, firstSeen_concat, ih, note, note]
      by_cases ha : a ∈ l <;> simp [hq, ha]
    · rw [List.filter_singleton, Bool.eq_false_iff.2 hq, Bool.cond_false, List.append_nil, ih, note]
      by_cases ha : a ∈ l <;> simp [hq, ha]

end ParallelAlgorithms
