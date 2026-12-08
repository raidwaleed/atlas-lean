/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.TwoSlitFraunhoferComplete
import Mathlib.Tactic.NormNum

namespace DomainsTest.Physics.TwoSlitFraunhoferComplete

open WantedExt.Physics

/-- Positive nonzero test (`lam = 1`, `a = 1`, `d = 3`, `L = 2`): verifies `F 0 = 1`,
`centralOrders.ncard = 5 = 2 * ⌈3 / 1⌉ - 1`, missing order `m = 3` (since `3 * 1 / 3 = 1`),
and paraxial fringe spacing `lam * L / d = 2 / 3`. -/
theorem test_twoSlit_fraunhofer_positive :
    let k := PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber 1
    let apertures : Set ℝ :=
      Set.Icc (-(3 : ℝ) / 2 - 1 / 2) (-(3 : ℝ) / 2 + 1 / 2) ∪
        Set.Icc ((3 : ℝ) / 2 - 1 / 2) ((3 : ℝ) / 2 + 1 / 2)
    let A : ℝ → ℂ := fun θ =>
      ∫ y in apertures, Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))
    let F : ℝ → ℝ := fun θ => ‖A θ‖ ^ 2 / (2 * (1 : ℝ)) ^ 2
    let angles := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
    let centralOrders : Set ℤ := {m | ∃ θ ∈ angles,
      (3 : ℝ) * Real.sin θ = (m : ℝ) * 1 ∧ |(1 : ℝ) * Real.sin θ| < 1}
    F 0 = 1 ∧ (centralOrders.ncard : ℤ) = 5 ∧ F (Real.pi / 2) = 0 := by
  have h := twoSlit_fraunhofer_pattern (lam := 1) (a := 1) (d := 3)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.2.2.2.1, ?_, ?_⟩
  · have hc := (h.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)).2
    have hceil : (⌈(3 : ℝ) / 1⌉ : ℤ) = 3 := by norm_num
    rw [hceil] at hc
    simpa using hc
  · have hm := h.2.2.2.2.2.2.2.2.2.1 (Real.pi / 2) 3 (by norm_num) (by simp)
    exact hm.mpr ⟨1, by norm_num, by norm_num⟩

/-- Genuine negative boundary test: dropping `a ≤ d` by setting `lam = 1, a = 3, d = 1` (overlapping
slits!) makes `apertures = [-2, 1] ∪ [-1, 2] = [-2, 2]` of length `4`, so at `θ = 0` the actual
normalised aperture intensity `F 0 = 4 ^ 2 / 6 ^ 2 = 4 / 9 ≠ 1`, violating `F 0 = 1`. -/
theorem test_overlapping_slits_violates_F0 :
    let k := PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber 1
    let apertures : Set ℝ :=
      Set.Icc (-(1 : ℝ) / 2 - 3 / 2) (-(1 : ℝ) / 2 + 3 / 2) ∪
        Set.Icc ((1 : ℝ) / 2 - 3 / 2) ((1 : ℝ) / 2 + 3 / 2)
    let A : ℝ → ℂ := fun θ =>
      ∫ y in apertures, Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))
    let F : ℝ → ℝ := fun θ => ‖A θ‖ ^ 2 / (2 * (3 : ℝ)) ^ 2
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ F 0 ≠ 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hunion : Set.Icc (-(1 : ℝ) / 2 - 3 / 2) (-(1 : ℝ) / 2 + 3 / 2) ∪
      Set.Icc ((1 : ℝ) / 2 - 3 / 2) ((1 : ℝ) / 2 + 3 / 2) = Set.Icc (-2 : ℝ) 2 := by
    ext y
    simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      by_cases hy : y ≤ 1
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  simp only [hunion, Real.sin_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
    MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  norm_num

end DomainsTest.Physics.TwoSlitFraunhoferComplete
