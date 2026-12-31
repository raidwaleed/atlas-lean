/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.OptimalCountingTimeSplit

/-! # Tests for the optimal division of counting time between source and background -/

open MeasureTheory ProbabilityTheory Set Domains.Physics

private lemma sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- With gross rate `4`, background rate `1` and total time `3`, the split `t_g = 2`, `t_b = 1`
-- minimises `4 / t_g + 1 / t_b`, since `2 / 1 = √(4 / 1)`.
example : IsMinOn (fun t : ℝ × ℝ => 4 / t.1 + 1 / t.2)
    {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = 3} (2, 1) := by
  have h := (optimalCountingTimeSplit (R_g := 4) (R_b := 1) (T := 3) (by norm_num) (by norm_num)
    (by norm_num)).2.1 (2, 1) ⟨by norm_num, by norm_num, by norm_num⟩
  refine h.mpr ?_
  rw [div_one, div_one, sqrt_four]

-- For the same rates and total time, the least value is `(√4 + √1) ^ 2 / 3 = 3`.
example : IsLeast ((fun t : ℝ × ℝ => 4 / t.1 + 1 / t.2) ''
    {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = 3}) 3 := by
  have h := (optimalCountingTimeSplit (R_g := 4) (R_b := 1) (T := 3) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.1
  rw [sqrt_four, Real.sqrt_one, show ((2 : ℝ) + 1) ^ 2 / 3 = 3 by norm_num] at h
  exact h

-- For the same rates, every minimiser has `t_g = √4 / (√4 + √1) * 3 = 2`, and equal division is
-- not optimal because the rates differ.
example (t : ℝ × ℝ) (ht : 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = 3)
    (hmin : IsMinOn (fun t : ℝ × ℝ => 4 / t.1 + 1 / t.2)
      {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = 3} t) :
    t.1 = 2 ∧ ¬ IsMinOn (fun t : ℝ × ℝ => 4 / t.1 + 1 / t.2)
      {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = 3} (3 / 2, 3 / 2) := by
  have h := optimalCountingTimeSplit (R_g := 4) (R_b := 1) (T := 3) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨?_, fun hhalf => absurd (h.2.2.2.2.mp hhalf) (by norm_num)⟩
  rw [(h.2.2.1 t ht).mp hmin, sqrt_four, Real.sqrt_one]
  norm_num

-- Independent Poisson counts of means `3 * 2` (gross rate `3`, time `2`) and `1 * 1` (background
-- rate `1`, time `1`) give a net rate of mean `2` and variance `3 / 2 + 1`.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N_g N_b : Ω → ℕ}
    (hN_g : HasLaw N_g (poissonMeasure ((3 : ℝ) * 2).toNNReal) P)
    (hN_b : HasLaw N_b (poissonMeasure ((1 : ℝ) * 1).toNNReal) P) (hind : IndepFun N_g N_b P) :
    ∫ ω, ((N_g ω : ℝ) / 2 - (N_b ω : ℝ) / 1) ∂P = 2 ∧
      Var[fun ω => (N_g ω : ℝ) / 2 - (N_b ω : ℝ) / 1; P] = 3 / 2 + 1 := by
  have h := netCountRate_mean_variance (R_g := 3) (R_b := 1) (t_g := 2) (t_b := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hN_g hN_b hind
  refine ⟨?_, by simpa using h.2⟩
  rw [h.1]
  norm_num

-- The hypothesis `R_b > 0` cannot be dropped: for `R_g > 0`, `R_b = 0` and any total time `T`,
-- the function `R_g / t_g + 0 / t_b` has no minimiser on the constraint set, since moving `t_g`
-- halfway towards `T` always lowers it.
example {R_g T : ℝ} (hR_g : 0 < R_g) :
    ¬ ∃ t ∈ {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = T},
      IsMinOn (fun t : ℝ × ℝ => R_g / t.1 + 0 / t.2)
        {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = T} t := by
  rintro ⟨t, ⟨hx, hy, hxy⟩, hmin⟩
  have hlt : t.1 < T := by linarith
  have h := isMinOn_iff.mp hmin ((t.1 + T) / 2, (T - t.1) / 2)
    ⟨by simp only; linarith, by simp only; linarith, by simp only; ring⟩
  simp only [zero_div, add_zero] at h
  have := div_lt_div_of_pos_left hR_g hx (show t.1 < (t.1 + T) / 2 by linarith)
  linarith

-- The page's statement with gross rate `4`, background rate `1` and total time `6`: the split
-- `t_g = 4`, `t_b = 2` minimises `4 / t_g + 1 / t_b`, and the least value is `3 / 2`.
example : IsMinOn (fun t : ℝ × ℝ => 4 / t.1 + 1 / t.2)
      {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = 6} (4, 2) ∧
    IsLeast ((fun t : ℝ × ℝ => 4 / t.1 + 1 / t.2) ''
      {t : ℝ × ℝ | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = 6}) (3 / 2) := by
  have h := (optimalCountingTimeSplit_sourceBackground.{0} (R_g := 4) (R_b := 1) (by norm_num)
    (by norm_num)).2 6 (by norm_num)
  refine ⟨(h.2.2.1 (4, 2) ⟨by norm_num, by norm_num, by norm_num⟩).mpr ?_, ?_⟩
  · rw [sqrt_four, Real.sqrt_one]
    norm_num
  · have hl := h.2.2.2.1
    rw [sqrt_four, Real.sqrt_one, show ((2 : ℝ) + 1) ^ 2 / 6 = 3 / 2 by norm_num] at hl
    exact hl
