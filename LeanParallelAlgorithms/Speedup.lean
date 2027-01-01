/-
Copyright (c) 2027 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The laws of Amdahl and Gustafson

A program has a part that must run alone and a part that can be divided among `N`
processors.

* **Amdahl**: the problem stays the same.  If the fraction `s` of the time on *one* processor
  is serial, the speedup is `1 / (s + (1 - s) / N)`; it stays below `1 / s` and tends to it.
* **Gustafson**: the problem grows until the time is used up again.  If the fraction `s` of the
  time on *`N`* processors is serial, the speedup is `s + (1 - s) N`; it has no bound.

They do not contradict each other.  `s` is measured in different runs, and after conversion the
two speedups are equal (`gustafson_eq_amdahl`).  Seen from one fixed `s`, they are the two ends
of a family in which the divisible work grows by a factor `G` (`scaled_one`, `scaled_self`,
`scaled_mono`; the law of Sun and Ni).
-/

namespace ParallelAlgorithms

open Filter Topology

/-- Amdahl: speedup with `N` processors if the fraction `s` of the sequential time is serial. -/
noncomputable def amdahl (s N : ℝ) : ℝ := 1 / (s + (1 - s) / N)

/-- Gustafson: speedup with `N` processors if the fraction `s` of the parallel time is serial. -/
def gustafson (s N : ℝ) : ℝ := s + (1 - s) * N

/-! ### From running times -/

/-- **Amdahl's law from times.**  A serial time `a` and a divisible time `b`. -/
theorem amdahl_eq {a b N : ℝ} (h : 0 < a + b) :
    (a + b) / (a + b / N) = amdahl (a / (a + b)) N := by
  have h1 : a / (a + b) + (1 - a / (a + b)) / N = (a + b / N) / (a + b) := by
    have : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
    rw [this, add_div, div_right_comm]
  rw [amdahl, h1, one_div_div]

/-- **Gustafson's law from times.**  The run on `N` processors takes `a` alone and `c` with all
of them; one processor needs `a + c N` for the same work. -/
theorem gustafson_eq {a c N : ℝ} (h : 0 < a + c) :
    (a + c * N) / (a + c) = gustafson (a / (a + c)) N := by
  rw [gustafson]; field_simp; ring

/-- **Amdahl's bound for every division of the work.**  Processor `i` gets the load `w i`, and
the run ends with the last one.  However the loads are chosen, the speedup is at most Amdahl's. -/
theorem speedup_le_amdahl {ι : Type*} [Fintype ι] [Nonempty ι] {a T : ℝ} (w : ι → ℝ)
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) (hpos : 0 < a + ∑ i, w i) (hT : ∀ i, a + w i ≤ T) :
    (a + ∑ i, w i) / T ≤ amdahl (a / (a + ∑ i, w i)) (Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hb : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hsum : ∑ i, w i ≤ Fintype.card ι * (T - a) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (le_sub_iff_add_le'.2 (hT i))
    simpa [mul_sub] using this
  rw [← amdahl_eq hpos]
  refine div_le_div_of_nonneg_left hpos.le ?_ ?_
  · rcases ha.eq_or_lt with rfl | ha
    · have : 0 < ∑ i, w i := by simpa using hpos
      positivity
    · positivity
  · have : (∑ i, w i) / Fintype.card ι ≤ T - a := by rw [div_le_iff₀ hN]; linarith
    linarith

/-! ### Amdahl: a bound that more processors do not lift -/

theorem amdahl_one (s : ℝ) : amdahl s 1 = 1 := by simp [amdahl]

/-- Without a serial part the speedup is the number of processors. -/
theorem amdahl_zero (N : ℝ) : amdahl 0 N = N := by simp [amdahl]

theorem amdahl_denom_pos {s N : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hN : 0 < N) :
    0 < s + (1 - s) / N := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hN
  · have : 0 ≤ (1 - s) / N := div_nonneg (by linarith) hN.le
    linarith

/-- More processors make it faster, … -/
theorem amdahl_lt {s N N' : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hN : 0 < N) (h : N < N') :
    amdahl s N < amdahl s N' := by
  have := div_lt_div_of_pos_left (sub_pos.2 h1) hN h
  exact one_div_lt_one_div_of_lt (amdahl_denom_pos h0 h1.le (hN.trans h)) (by linarith)

/-- … but **never by the factor `1 / s`**, … -/
theorem amdahl_lt_limit {s N : ℝ} (h0 : 0 < s) (h1 : s < 1) (hN : 0 < N) :
    amdahl s N < 1 / s := by
  have : 0 < (1 - s) / N := div_pos (by linarith) hN
  exact one_div_lt_one_div_of_lt h0 (by linarith)

/-- … which is the limit. -/
theorem tendsto_amdahl {s : ℝ} (h0 : s ≠ 0) :
    Tendsto (fun N : ℕ => amdahl s N) atTop (𝓝 (1 / s)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 - s)).const_add s
  rw [add_zero] at h
  simpa [amdahl, one_div] using h.inv₀ h0

/-- The processors needed for a speedup `S` below the limit. -/
theorem le_amdahl_iff {s N S : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hN : 0 < N) (hS : s * S < 1) :
    S ≤ amdahl s N ↔ (1 - s) * S / (1 - s * S) ≤ N := by
  have hd := amdahl_denom_pos h0 h1 hN
  rw [amdahl, le_div_iff₀ hd, div_le_iff₀ (by linarith)]
  have : S * (s + (1 - s) / N) = s * S + (1 - s) * S / N := by ring
  rw [this, ← le_sub_iff_add_le', div_le_iff₀ hN, mul_comm N]

/-! ### Replacing one stage -/

/-- The speedup of the whole if a stage that takes the fraction `f` of the time is made `k`
times as fast (slower, if `k < 1`). -/
noncomputable def stage (f k : ℝ) : ℝ := 1 / ((1 - f) + f / k)

/-- It is Amdahl's formula with `1 - f` as the serial part. -/
theorem stage_eq_amdahl (f k : ℝ) : stage f k = amdahl (1 - f) k := by
  rw [stage, amdahl, sub_sub_cancel]

/-- However fast the stage becomes, the whole stays below `1 / (1 - f)`. -/
theorem stage_lt {f k : ℝ} (h0 : 0 < f) (h1 : f < 1) (hk : 0 < k) : stage f k < 1 / (1 - f) := by
  rw [stage_eq_amdahl]; exact amdahl_lt_limit (by linarith) (by linarith) hk

/-- The whole gains if and only if the stage itself becomes faster, all costs included. -/
theorem one_lt_stage_iff {f k : ℝ} (h0 : 0 < f) (h1 : f < 1) (hk : 0 < k) :
    1 < stage f k ↔ 1 < k := by
  have hd : 0 < 1 - f + f / k := by have := div_pos h0 hk; linarith
  rw [stage, lt_div_iff₀ hd, one_mul]
  constructor
  · intro h
    have : f / k < f := by linarith
    rw [div_lt_iff₀ hk] at this
    nlinarith
  · intro h
    have : f / k < f := by rw [div_lt_iff₀ hk]; nlinarith
    linarith

/-! ### Gustafson: no bound if the problem grows -/

/-- The usual form: every further processor adds `1 - s`. -/
theorem gustafson_eq' (s N : ℝ) : gustafson s N = N - s * (N - 1) := by
  rw [gustafson]; ring

theorem tendsto_gustafson {s : ℝ} (h1 : s < 1) :
    Tendsto (fun N : ℕ => gustafson s N) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 h1))

/-! ### One law in two forms -/

/-- **The laws agree.**  The serial fraction `s` of the run on `N` processors is the fraction
`s / (s + (1 - s) N)` of the run on one.  With it Amdahl's formula gives Gustafson's. -/
theorem gustafson_eq_amdahl {s N : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hN : 0 < N) :
    gustafson s N = amdahl (s / gustafson s N) N := by
  have hb : 0 ≤ (1 - s) * N := mul_nonneg (by linarith) hN.le
  have hp : 0 < s + (1 - s) * N := by
    rcases h0.eq_or_lt with rfl | h0
    · simpa using hN
    · linarith
  have h := amdahl_eq (N := N) hp
  rw [mul_div_cancel_right₀ _ hN.ne', show s + (1 - s) = 1 by ring, div_one] at h
  exact h

/-- Speedup if the divisible part of the work is `G` times as large. -/
noncomputable def scaled (s G N : ℝ) : ℝ := (s + (1 - s) * G) / (s + (1 - s) * G / N)

/-- The work stays the same: Amdahl. -/
theorem scaled_one (s N : ℝ) : scaled s 1 N = amdahl s N := by simp [scaled, amdahl]

/-- The work grows with the processors: Gustafson. -/
theorem scaled_self {s N : ℝ} (hN : N ≠ 0) : scaled s N N = gustafson s N := by
  simp [scaled, gustafson, hN]

/-- The larger the divisible work, the larger the speedup. -/
theorem scaled_mono {s G G' N : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hG : 0 < G) (h : G ≤ G')
    (hN : 1 ≤ N) : scaled s G N ≤ scaled s G' N := by
  have hN0 : 0 < N := by linarith
  have pos : ∀ g, 0 < g → 0 < s + (1 - s) * g / N := fun g hg => by
    rcases h0.eq_or_lt with rfl | h0
    · simp only [sub_zero, one_mul, zero_add]; positivity
    · have : 0 ≤ (1 - s) * g / N := div_nonneg (mul_nonneg (by linarith) hg.le) hN0.le
      linarith
  rw [scaled, scaled, div_le_div_iff₀ (pos G hG) (pos G' (hG.trans_le h))]
  have key : 0 ≤ s * (1 - s) * (G' - G) * (1 - 1 / N) :=
    mul_nonneg (mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith))
      (by rw [sub_nonneg, div_le_one hN0]; exact hN)
  have : (s + (1 - s) * G') * (s + (1 - s) * G / N) - (s + (1 - s) * G) * (s + (1 - s) * G' / N)
      = s * (1 - s) * (G' - G) * (1 - 1 / N) := by ring
  linarith

/-- For one and the same `s` Amdahl's speedup is at most Gustafson's. -/
theorem amdahl_le_gustafson {s N : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hN : 1 ≤ N) :
    amdahl s N ≤ gustafson s N := by
  rw [← scaled_one, ← scaled_self (by linarith : N ≠ 0)]
  exact scaled_mono h0 h1 one_pos hN hN

end ParallelAlgorithms
