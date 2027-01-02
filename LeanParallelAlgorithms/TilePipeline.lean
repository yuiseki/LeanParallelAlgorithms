/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanParallelAlgorithms.Group

/-!
# A tile pipeline

Features are cut into pieces, each with the key of a tile; the pieces of a tile, in the order of
the features, are made into its content; the tiles are written in the order of their keys.

```
features --cut--> (key, piece) --by key--> key ↦ pieces --make--> (key, content) --sort--> archive
```

`cut` and `make` are arbitrary functions, but `make` sees only the key and the pieces of its tile.
Something that depends on other tiles of the bucket, such as an order by numbers given out in the
bucket, is not covered (`Examples.number_order_depends`).  The archive does not depend on how the features are
divided into blocks, how the keys are divided into buckets, or in which order the buckets and the
tiles are finished (`archive_of_buckets`).  Blocks may even arrive in any order if each carries
its number (`flatMap_sortBy_number`).
-/

namespace ParallelAlgorithms

variable {F P T κ β : Type*} [LinearOrder κ] [LinearOrder β]

/-- The pieces of tile `k`, in the order of the features. -/
def pieces (cut : F → List (κ × P)) (k : κ) (fs : List F) : List P :=
  (part Prod.fst k (fs.flatMap cut)).map Prod.snd

/-- The tiles named by `ks`, each made from its pieces. -/
def archive (cut : F → List (κ × P)) (make : κ → List P → T) (ks : List κ) (fs : List F) :
    List (κ × T) := ks.map fun k => (k, make k (pieces cut k fs))

/-- **Cutting respects division into blocks**: the pieces of a tile are those of the blocks one
after the other. -/
theorem pieces_flatten (cut : F → List (κ × P)) (k : κ) (L : List (List F)) :
    pieces cut k L.flatten = (L.map (pieces cut k)).flatten := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, ← ih]
    simp [pieces, part_append]

/-- A feature without a piece in the tile does not matter. -/
theorem pieces_filter (cut : F → List (κ × P)) (k : κ) (fs : List F) (q : F → Bool)
    (hq : ∀ f ∈ fs, ∀ x ∈ cut f, x.1 = k → q f = true) :
    pieces cut k (fs.filter q) = pieces cut k fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have ih := ih fun g hg => hq g (List.mem_cons_of_mem _ hg)
    have e : pieces cut k (f :: fs) = pieces cut k [f] ++ pieces cut k fs := by
      simp [pieces, part_append]
    rw [e, ← ih, List.filter_cons]
    split_ifs with h
    · simp [pieces, part_append]
    · have : pieces cut k [f] = [] := by
        rw [pieces, List.map_eq_nil_iff, part, List.filter_eq_nil_iff]
        intro x hx hk
        exact h (hq f (by simp) x (by simpa using hx) (by simpa using hk))
      rw [this, List.nil_append]

/-- **The archive does not depend on the schedule.**  Features come in blocks `L`; every bucket
of `bs` holds only the pieces of its tiles; the tiles come out in any order `out`.  Sorted by
key, they are the archive. -/
theorem archive_of_buckets (cut : F → List (κ × P)) (make : κ → List P → T)
    (bucket : κ → β) (ks : List κ) (hks : ks.Pairwise (· < ·)) (L : List (List F)) (bs : List β)
    (hbs : bs.Nodup) (hb : ∀ k ∈ ks, bucket k ∈ bs) (out : List (κ × T))
    (hout : out.Perm (bs.flatMap fun b => (ks.filter fun k => bucket k = b).map fun k =>
      (k, make k ((part Prod.fst k ((L.map fun u => (u.flatMap cut).filter fun x =>
        bucket x.1 = b).flatten)).map Prod.snd)))) :
    sortBy Prod.fst out = archive cut make ks L.flatten := by
  have inner : ∀ b, ((ks.filter fun k => bucket k = b).map fun k =>
      (k, make k ((part Prod.fst k ((L.map fun u => (u.flatMap cut).filter fun x =>
        bucket x.1 = b).flatten)).map Prod.snd))) =
      (ks.filter fun k => bucket k = b).map fun k => (k, make k (pieces cut k L.flatten)) := by
    intro b
    refine List.map_congr_left fun k hk => ?_
    have hk : bucket k = b := by simpa using (List.mem_filter.1 hk).2
    have e : part Prod.fst k ((L.map fun u => (u.flatMap cut).filter fun x =>
        bucket x.1 = b).flatten) = part Prod.fst k (L.flatten.flatMap cut) := by
      rw [part_flatten, List.map_map]
      have : (part Prod.fst k ∘ fun u : List F => (u.flatMap cut).filter fun x =>
          decide (bucket x.1 = b)) = fun u => part Prod.fst k (u.flatMap cut) := by
        funext u
        simp only [Function.comp, part, List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases h : x.1 = k <;> simp [h, hk]
      rw [this]
      clear this hout
      induction L with
      | nil => rfl
      | cons u L ih => simp [part_append, ih]
    rw [e, pieces]
  simp only [inner] at hout
  have hperm : out.Perm (archive cut make ks L.flatten) := by
    refine hout.trans ?_
    simp only [← List.map_flatMap]
    refine List.Perm.map _ ?_
    refine (List.perm_ext_iff_of_nodup ?_ (hks.imp fun h => h.ne)).2 fun k => ?_
    · refine List.nodup_flatMap.2 ⟨fun b _ => (hks.imp fun h => h.ne).filter _, ?_⟩
      refine hbs.imp fun {b c} hbc k hk hk' => hbc ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hk hk'
      exact hk.2.symm.trans hk'.2
    · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, hb k h, h, rfl⟩⟩
  have hs : (archive cut make ks L.flatten).Pairwise fun a b => a.1 < b.1 := by
    rw [archive, List.pairwise_map]; exact hks
  refine ((sortBy_perm _ _).trans hperm).eq_of_pairwise (le := fun a b => a.1 ≤ b.1) ?_
    (sortBy_sorted _ _) (hs.imp le_of_lt)
  intro a b ha hb h1 h2
  have ha' := hperm.mem_iff.1 ((sortBy_perm _ _).mem_iff.1 ha)
  simp only [archive, List.mem_map] at ha' hb
  obtain ⟨k, _, rfl⟩ := ha'
  obtain ⟨k', _, rfl⟩ := hb
  obtain rfl : k = k' := le_antisymm h1 h2
  rfl

/-- **Blocks in any order.**  If each block carries its number, sorting by it restores the order
in which the features were read. -/
theorem flatMap_sortBy_number {α : Type*} (L : List (List α)) (got : List (ℕ × List α))
    (h : got.Perm (L.zipIdx.map Prod.swap)) :
    (sortBy Prod.fst got).flatMap Prod.snd = L.flatten := by
  have hs : (L.zipIdx.map Prod.swap).Pairwise fun a b => a.1 < b.1 := by
    have := List.pairwise_lt_range' (s := 0) (n := L.length)
    rw [← List.zipIdx_map_snd 0 L, List.pairwise_map] at this
    rwa [List.pairwise_map]
  have e : sortBy Prod.fst got = L.zipIdx.map Prod.swap := by
    refine ((sortBy_perm _ _).trans h).eq_of_pairwise (le := fun a b => a.1 ≤ b.1) ?_
      (sortBy_sorted _ _) (hs.imp le_of_lt)
    intro a b ha hb h1 h2
    have ha := h.mem_iff.1 ((sortBy_perm _ _).mem_iff.1 ha)
    have e1 : a.1 = b.1 := le_antisymm h1 h2
    simp only [List.mem_map, Prod.exists] at ha hb
    obtain ⟨x, i, hx, rfl⟩ := ha
    obtain ⟨y, j, hy, rfl⟩ := hb
    obtain rfl : i = j := e1
    have h3 := List.mem_zipIdx_iff_getElem?.1 hx
    have h4 := List.mem_zipIdx_iff_getElem?.1 hy
    obtain rfl : x = y := Option.some.inj (h3.symm.trans h4)
    rfl
  rw [e, List.flatMap_map, List.flatMap_def]
  congr 1
  simp

end ParallelAlgorithms
