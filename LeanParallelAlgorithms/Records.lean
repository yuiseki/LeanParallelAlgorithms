/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/-!
# Records of different sizes, decoded at the same time

A file is a row of records, each of which tells where it ends.  Read from the start it looks
sequential, as a record begins where the one before ends.  But only the beginnings are
sequential: cut at any of them, the parts decode alone (`decode_flatten`).  Writing down some
beginnings, or finding them by stepping over the records without making them
(`starts_eq`), is enough.
-/

namespace ParallelAlgorithms

variable {α β : Type*}

/-- Decode at most `n` records from the front; `none` if something else is met. -/
def decode (read : List β → Option (α × List β)) : ℕ → List β → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b :: bs => (read (b :: bs)).bind fun x => (decode read n x.2).map (x.1 :: ·)

variable {read : List β → Option (α × List β)} {write : α → List β}

/-- What is written is read back, if each record is read whatever follows it. -/
theorem decode_flatMap (h : ∀ a r, read (write a ++ r) = some (a, r)) (h0 : ∀ a, write a ≠ [])
    (l : List α) {n : ℕ} (hn : l.length ≤ n) : decode read n (l.flatMap write) = some l := by
  induction l generalizing n with
  | nil => cases n <;> simp [decode]
  | cons a l ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (h0 a)
    have hr := h a (l.flatMap write)
    rw [List.flatMap_cons]
    rw [hb, List.cons_append] at hr ⊢
    rw [decode, hr]
    simp [ih (n := m) (by simpa using hn)]

/-- **Parts cut between records decode alone.**  The records of the file are those of its parts,
one after the other. -/
theorem decode_flatten (h : ∀ a r, read (write a ++ r) = some (a, r)) (h0 : ∀ a, write a ≠ [])
    (L : List (List α)) {n : ℕ} (hn : L.flatten.length ≤ n) :
    decode read n (L.map fun l => l.flatMap write).flatten =
      (L.mapM fun l => decode read n (l.flatMap write)).map List.flatten := by
  have h1 : (L.map fun l => l.flatMap write).flatten = L.flatten.flatMap write := by
    clear hn
    induction L with
    | nil => rfl
    | cons l L ih => simp [ih]
  have h2 : (L.mapM fun l => decode read n (l.flatMap write)) = some L := by
    clear h1
    induction L with
    | nil => rfl
    | cons l L ih =>
      rw [List.flatten_cons, List.length_append] at hn
      simp [List.mapM_cons, decode_flatMap h h0 l (n := n) (by omega), ih (by omega)]
  rw [h1, h2, decode_flatMap h h0 _ hn]
  rfl

/-- **Where records begin** is known from their sizes alone: record `i` begins at the sum of the
sizes before it, and dropping so much leaves the records from `i` on. -/
theorem starts_eq (l : List α) (i : ℕ) :
    (l.flatMap write).drop ((l.take i).map fun a => (write a).length).sum =
      (l.drop i).flatMap write := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons, ← List.drop_drop,
        List.drop_left, ih, List.drop_succ_cons]

end ParallelAlgorithms
