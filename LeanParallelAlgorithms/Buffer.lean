/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

/-!
# Growing and shrinking in parts

Near areas are joined by growing them, uniting them and shrinking the union.  Growing respects
unions, so every area can be grown alone and the union taken in any bracketing
(`grow_iUnion`).  Shrinking does not (`shrink_union_ne`), but it does for closed parts that do not
meet, if the shape by which one shrinks is connected (`shrink_iUnion`).  So the parts that are
left after the union can again be shrunk at the same time (`close_iUnion`).
-/

namespace ParallelAlgorithms

open Set Pointwise

variable {E ι : Type*} [AddGroup E]

/-- All points reached from `A` by a step of `S`. -/
def grow (S A : Set E) : Set E := A + S

/-- The points from which every step of `S` stays in `A`. -/
def shrink (S A : Set E) : Set E := {x | ∀ s ∈ S, x + s ∈ A}

/-- **Each area can be grown alone.** -/
theorem grow_iUnion (S : Set E) (A : ι → Set E) : grow S (⋃ i, A i) = ⋃ i, grow S (A i) :=
  Set.iUnion_add _ _

theorem grow_union (S A B : Set E) : grow S (A ∪ B) = grow S A ∪ grow S B := Set.union_add

theorem shrink_mono (S : Set E) {A B : Set E} (h : A ⊆ B) : shrink S A ⊆ shrink S B :=
  fun _ hx s hs => h (hx s hs)

/-- The two belong together: growing into `B` is the same as lying in the shrunk `B`. -/
theorem grow_subset_iff (S A B : Set E) : grow S A ⊆ B ↔ A ⊆ shrink S B := by
  rw [grow, Set.add_subset_iff]; rfl

variable [TopologicalSpace E] [ContinuousAdd E]

/-- **Separate parts can be shrunk alone.** -/
theorem shrink_iUnion [Finite ι] {S : Set E} (hS : IsConnected S) {A : ι → Set E}
    (hc : ∀ i, IsClosed (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    shrink S (⋃ i, A i) = ⋃ i, shrink S (A i) := by
  refine Subset.antisymm (fun x hx => ?_)
    (iUnion_subset fun i => shrink_mono S (subset_iUnion A i))
  have hp : IsPreconnected ((x + ·) '' S) :=
    hS.isPreconnected.image _ (continuous_const.add continuous_id).continuousOn
  obtain ⟨s, hs⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hx s hs)
  have hrest : IsClosed (⋃ j : {j // j ≠ i}, A j) := isClosed_iUnion_of_finite fun j => hc j
  have hdis : Disjoint (A i) (⋃ j : {j // j ≠ i}, A j) :=
    disjoint_iUnion_right.2 fun j => hd j.2.symm
  have hcov : (x + ·) '' S ⊆ A i ∪ ⋃ j : {j // j ≠ i}, A j := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hx t ht)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hp _ _ (hc i) hrest hcov
    (by rw [hdis.inter_eq, inter_empty]) with h | h
  · exact mem_iUnion.2 ⟨i, fun t ht => h ⟨t, ht, rfl⟩⟩
  · exact absurd (h ⟨s, hs, rfl⟩) (disjoint_left.1 hdis hi)

/-- **Joining near areas in parts.**  If the grown areas unite to closed parts `G j` that do not
meet, each part is shrunk alone. -/
theorem close_iUnion {κ : Type*} [Finite κ] {S S' : Set E} (hS : IsConnected S') (A : ι → Set E)
    (G : κ → Set E) (hG : ⋃ i, grow S (A i) = ⋃ j, G j) (hc : ∀ j, IsClosed (G j))
    (hd : Pairwise (Function.onFun Disjoint G)) :
    shrink S' (grow S (⋃ i, A i)) = ⋃ j, shrink S' (G j) := by
  rw [grow_iUnion, hG, shrink_iUnion hS hc hd]

/-- **Parts that meet cannot.**  The intervals `[0, 1]` and `[1, 2]`, shrunk by `1/2` on both
sides, leave one point each, but their union leaves `[1/2, 3/2]`. -/
theorem shrink_union_ne :
    shrink (Icc (-1 / 2 : ℝ) (1 / 2)) (Icc 0 1 ∪ Icc 1 2) ≠
      shrink (Icc (-1 / 2) (1 / 2)) (Icc 0 1) ∪ shrink (Icc (-1 / 2) (1 / 2)) (Icc 1 2) := by
  intro h
  have h1 : (1 : ℝ) ∈ shrink (Icc (-1 / 2 : ℝ) (1 / 2)) (Icc 0 1 ∪ Icc 1 2) := by
    intro s hs
    rw [Set.mem_Icc] at hs
    rcases le_total s 0 with h | h
    · left; constructor <;> linarith [hs.1, hs.2]
    · right; constructor <;> linarith [hs.1, hs.2]
  rw [h] at h1
  rcases h1 with h1 | h1
  · have := (h1 (1 / 2) ⟨by norm_num, le_rfl⟩).2; norm_num at this
  · have := (h1 (-1 / 2) ⟨le_rfl, by norm_num⟩).1; norm_num at this

end ParallelAlgorithms
