/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Grouping by key is a stable sort, and can be done in buckets

Two lists sorted by a key are equal if for every key they hold the same elements in the same
order (`eq_of_parts`).  So a stable sort can be done separately for buckets of keys, as long as
the buckets follow each other like their keys (`sort_eq_flatMap`).
-/

namespace ParallelAlgorithms

variable {α κ β : Type*} [LinearOrder κ] [LinearOrder β]

/-- Stable sort by a key. -/
def sortBy (key : α → κ) (l : List α) : List α := l.mergeSort fun a b => decide (key a ≤ key b)

/-- The elements with key `k`, in their order. -/
def part [DecidableEq κ] (key : α → κ) (k : κ) (l : List α) : List α := l.filter fun a => key a = k

theorem part_append (key : α → κ) (k : κ) (u v : List α) :
    part key k (u ++ v) = part key k u ++ part key k v := List.filter_append ..

theorem part_flatten (key : α → κ) (k : κ) (L : List (List α)) :
    part key k L.flatten = (L.map (part key k)).flatten := by
  rw [part, List.filter_flatten]; rfl

theorem sortBy_perm (key : α → κ) (l : List α) : (sortBy key l).Perm l := List.mergeSort_perm ..

theorem sortBy_sorted (key : α → κ) (l : List α) :
    (sortBy key l).Pairwise fun a b => key a ≤ key b := by
  refine (List.pairwise_mergeSort ?_ ?_ l).imp (by simp)
  · intro a b c; simpa using le_trans
  · intro a b; simpa using le_total _ _

/-- The sort is stable: elements of one key keep their order. -/
theorem part_sortBy (key : α → κ) (k : κ) (l : List α) :
    part key k (sortBy key l) = part key k l := by
  symm
  refine List.Sublist.eq_of_length ?_ ((sortBy_perm key l).filter _).length_eq.symm
  have hs : (part key k l).Sublist (sortBy key l) := by
    refine List.sublist_mergeSort ?_ ?_ ?_ List.filter_sublist
    · intro a b c; simpa using le_trans
    · intro a b; simpa using le_total _ _
    · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
      simp only [part, List.mem_filter, decide_eq_true_eq] at ha hb
      simp [ha.2, hb.2]
  have := hs.filter fun a => decide (key a = k)
  rwa [part, List.filter_filter, show (fun a => decide (key a = k) && decide (key a = k)) =
    fun a => decide (key a = k) from funext fun a => Bool.and_self _] at this

/-- **A sorted list is known from its parts.** -/
theorem eq_of_parts (key : α → κ) {u v : List α} (hu : u.Pairwise fun a b => key a ≤ key b)
    (hv : v.Pairwise fun a b => key a ≤ key b) (h : ∀ k, part key k u = part key k v) :
    u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simpa [part] using h (key b)
  | cons a u ih =>
    cases v with
    | nil => simpa [part] using h (key a)
    | cons b v =>
      rw [List.pairwise_cons] at hu hv
      have ha : a ∈ b :: v := by
        have : a ∈ part key (key a) (b :: v) := h (key a) ▸ by simp [part]
        exact List.mem_of_mem_filter this
      have hb : b ∈ a :: u := by
        have : b ∈ part key (key b) (a :: u) := h (key b) ▸ by simp [part]
        exact List.mem_of_mem_filter this
      have hab : key a = key b := by
        refine le_antisymm ?_ ?_
        · rcases List.mem_cons.1 hb with e | hb
          · rw [e]
          · exact hu.1 b hb
        · rcases List.mem_cons.1 ha with e | ha
          · rw [e]
          · exact hv.1 a ha
      have e := h (key a)
      simp only [part, List.filter_cons, hab, decide_true, ite_true] at e
      obtain rfl := (List.cons.inj e).1
      congr 1
      refine ih hu.2 hv.2 fun k => ?_
      have := h k
      simp only [part, List.filter_cons] at this ⊢
      split_ifs at this
      · exact (List.cons.inj this).2
      · exact this

/-- **Sorting in buckets.**  `bucket` follows the order of the keys, and `bs` names all buckets
that occur, in order.  The stable sort is the sorted buckets one after the other. -/
theorem sort_eq_flatMap (key : α → κ) (bucket : κ → β) (hb : Monotone bucket) (l : List α)
    (bs : List β) (hs : bs.Pairwise (· < ·)) (hl : ∀ a ∈ l, bucket (key a) ∈ bs) :
    sortBy key l = bs.flatMap fun b => sortBy key (l.filter fun a => bucket (key a) = b) := by
  refine eq_of_parts key (sortBy_sorted key l) ?_ fun k => ?_
  · rw [List.pairwise_flatMap]
    refine ⟨fun b _ => sortBy_sorted key _, hs.imp fun {b c} hbc x hx y hy => ?_⟩
    have hx := (sortBy_perm key _).mem_iff.1 hx
    have hy := (sortBy_perm key _).mem_iff.1 hy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact (hb.reflect_lt (by rw [hx.2, hy.2]; exact hbc)).le
  · rw [part_sortBy]
    conv_rhs => rw [part, List.filter_flatMap]
    have e : ∀ b, (sortBy key (l.filter fun a => bucket (key a) = b)).filter
        (fun a => decide (key a = k)) = if bucket k = b then part key k l else [] := fun b => by
      change part key k (sortBy key _) = _
      rw [part_sortBy, part, List.filter_filter]
      split_ifs with h
      · refine List.filter_congr fun a _ => ?_
        by_cases hk : key a = k <;> simp [hk, h]
      · refine List.filter_eq_nil_iff.2 fun a _ => ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        rintro rfl; exact h
    simp only [e]
    by_cases hk : bucket k ∈ bs
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hk
      have hn : (s ++ bucket k :: t).Nodup := hs.imp fun h => h.ne
      rw [List.nodup_append, List.nodup_cons] at hn
      have h1 : (s.flatMap fun b => if bucket k = b then part key k l else []) = [] :=
        List.flatMap_eq_nil_iff.2 fun b hb =>
          ite_eq_right_of_eq_false _ _ (eq_false (hn.2.2 b hb _ (by simp)).symm)
      have h2 : (t.flatMap fun b => if bucket k = b then part key k l else []) = [] :=
        List.flatMap_eq_nil_iff.2 fun b hb =>
          ite_eq_right_of_eq_false _ _ (eq_false fun e => hn.2.1.1 (e ▸ hb))
      rw [List.flatMap_append, List.flatMap_cons, h1, h2]
      simp [part]
    · have h1 : (bs.flatMap fun b => if bucket k = b then part key k l else []) = [] :=
        List.flatMap_eq_nil_iff.2 fun b hb =>
          ite_eq_right_of_eq_false _ _ (eq_false fun e => hk (e ▸ hb))
      rw [h1]
      refine List.filter_eq_nil_iff.2 fun a ha => ?_
      simp only [decide_eq_true_eq]
      rintro rfl; exact hk (hl a ha)

end ParallelAlgorithms
