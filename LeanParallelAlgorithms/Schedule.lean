/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# How long independent jobs take

Jobs of different lengths are given to `N` workers.  No schedule ends before the average load,
before the longest job, or before a worker that alone has to do a given part is done
(`average_le`, `job_le`, `chain_le`).  Giving each job to a worker that is free first is at most
the longest job (times `1 - 1/N`) worse than the average (`greedy_le`; Graham 1966).  So once the
average is small, only splitting the longest job helps.
-/

namespace ParallelAlgorithms

open Finset

variable {ι ω : Type*} [Fintype ω] [Nonempty ω] [DecidableEq ω]

/-- The load of worker `w` if job `i` is done by `who i`. -/
def load (who : ι → ω) (t : ι → ℝ) (jobs : Finset ι) (w : ω) : ℝ :=
  ∑ i ∈ jobs with who i = w, t i

omit [Nonempty ω] in
theorem sum_load (who : ι → ω) (t : ι → ℝ) (jobs : Finset ι) :
    ∑ w, load who t jobs w = ∑ i ∈ jobs, t i :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

/-- No schedule ends before the average load. -/
theorem average_le (who : ι → ω) (t : ι → ℝ) (jobs : Finset ι) {T : ℝ}
    (hT : ∀ w, load who t jobs w ≤ T) : (∑ i ∈ jobs, t i) / Fintype.card ω ≤ T := by
  have hN : (0 : ℝ) < Fintype.card ω := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hN, ← sum_load who t jobs, mul_comm]
  simpa using Finset.sum_le_sum fun w (_ : w ∈ univ) => hT w

omit [Fintype ω] [Nonempty ω] in
/-- Jobs that one worker has to do one after another take as long as all of them together. -/
theorem chain_le (who : ι → ω) (t : ι → ℝ) (jobs chain : Finset ι) {T : ℝ} {w : ω}
    (h0 : ∀ i ∈ jobs, 0 ≤ t i) (hc : chain ⊆ jobs) (hw : ∀ i ∈ chain, who i = w)
    (hT : ∀ w, load who t jobs w ≤ T) : ∑ i ∈ chain, t i ≤ T := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hT w)
  · exact fun i hi => mem_filter.2 ⟨hc hi, hw i hi⟩
  · exact fun i hi _ => h0 i (mem_filter.1 hi).1

omit [Fintype ω] [Nonempty ω] in
/-- No schedule ends before the longest job. -/
theorem job_le (who : ι → ω) (t : ι → ℝ) (jobs : Finset ι) {T : ℝ}
    (h0 : ∀ i ∈ jobs, 0 ≤ t i) (hT : ∀ w, load who t jobs w ≤ T) {i : ι} (hi : i ∈ jobs) :
    t i ≤ T := by
  simpa using chain_le who t jobs {i} h0 (by simpa using hi) (w := who i) (by simp) hT

/-- The loads after the jobs of a list are given out, each to a worker with the least load. -/
inductive Greedy : List ℝ → (ω → ℝ) → Prop
  | nil : Greedy [] fun _ => 0
  | step {l : List ℝ} {L : ω → ℝ} (t : ℝ) (w : ω) (h : Greedy l L) (hw : ∀ v, L w ≤ L v) :
      Greedy (l ++ [t]) (Function.update L w (L w + t))

omit [Nonempty ω] in
theorem Greedy.sum {l : List ℝ} {L : ω → ℝ} (h : Greedy l L) : ∑ w, L w = l.sum := by
  induction h with
  | nil => simp
  | @step l L t w h hw ih =>
    have : Function.update L w (L w + t) = fun v => L v + if v = w then t else 0 := by
      funext v; by_cases hv : v = w
      · subst hv; simp
      · simp [hv]
    rw [this, Finset.sum_add_distrib, ih]; simp

/-- **Graham's bound.**  If whoever is free takes the next job, in any order of the jobs, all is
done after at most the average load plus `1 - 1/N` of the longest job. -/
theorem greedy_le {l : List ℝ} {L : ω → ℝ} (h : Greedy l L) {m : ℝ} (hm : ∀ t ∈ l, t ≤ m)
    (h0 : ∀ t ∈ l, 0 ≤ t) (hm0 : 0 ≤ m) (w : ω) :
    L w ≤ l.sum / Fintype.card ω + (1 - 1 / Fintype.card ω) * m := by
  have hN : (1 : ℝ) ≤ Fintype.card ω := by exact_mod_cast Fintype.card_pos
  have hN0 : (0 : ℝ) < Fintype.card ω := by linarith
  have hc : 0 ≤ 1 - 1 / (Fintype.card ω : ℝ) := by rw [sub_nonneg, div_le_one hN0]; exact hN
  induction h generalizing w with
  | nil => simpa using mul_nonneg hc hm0
  | @step l L t v h hv ih =>
    have ih := ih (fun t ht => hm t (by simp [ht])) (fun t ht => h0 t (by simp [ht]))
    have ht := hm t (by simp)
    have ht0 := h0 t (by simp)
    rw [List.sum_append, List.sum_singleton]
    by_cases hw : w = v
    · subst hw
      have hle : L w ≤ l.sum / Fintype.card ω := by
        rw [le_div_iff₀ hN0, ← h.sum, mul_comm]
        simpa using Finset.sum_le_sum fun u (_ : u ∈ univ) => hv u
      rw [Function.update_self]
      have : (1 - 1 / (Fintype.card ω : ℝ)) * t ≤ (1 - 1 / Fintype.card ω) * m :=
        mul_le_mul_of_nonneg_left ht hc
      have e : (l.sum + t) / Fintype.card ω = l.sum / Fintype.card ω + 1 / Fintype.card ω * t := by
        ring
      rw [e]; linarith
    · rw [Function.update_of_ne hw]
      refine (ih w).trans ?_
      have : l.sum / (Fintype.card ω : ℝ) ≤ (l.sum + t) / Fintype.card ω :=
        div_le_div_of_nonneg_right (by linarith) hN0.le
      linarith

end ParallelAlgorithms
