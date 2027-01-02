/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ThinShellBoundsKlartagLehec2025WidthBound

/-!
# Tests for the Klartag–Lehec bound for the thin-shell width

The constant does not depend on the dimension: the widths of all positive dimensions have a finite
supremum, and one constant controls the deviation of the radius from `√n` for the standard Gaussian
measure and for the uniform measure on the isotropic cube in every dimension.
-/

public section

open MeasureTheory MathlibExt.Probability.ThinShell
open scoped ENNReal

namespace MathlibExtTest.Probability.ThinShellBoundsKlartagLehec2025WidthBound

/-- A single constant works in all dimensions, so the supremum of the widths is finite. -/
example : ⨆ n : ℕ, thinShellWidth (n + 1) < ⊤ := by
  obtain ⟨C, _, h⟩ := klartagLehec2025_width_bound
  exact (iSup_le fun n => h (n + 1) n.succ_pos).trans_lt ENNReal.ofReal_lt_top

/-- Chebyshev's inequality for the radius, from a bound for the thin-shell width. -/
theorem deviation_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) {C r : ℝ} (hr : 0 < r)
    (h : thinShellWidth n ≤ ENNReal.ofReal C) :
    μ {x | r ≤ |‖x‖ - √(n : ℝ)|} ≤ ENNReal.ofReal C ^ 2 / ENNReal.ofReal (r ^ 2) := by
  have hle : (∫⁻ x, ENNReal.ofReal ((‖x‖ - √(n : ℝ)) ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ thinShellWidth n :=
    ENNReal.rpow_le_rpow (le_sSup ⟨μ, hμ, rfl⟩) (by norm_num)
  have hsq := ENNReal.rpow_le_rpow (hle.trans h) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at hsq
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hm := meas_ge_le_lintegral_div (μ := μ)
    (f := fun x => ENNReal.ofReal ((‖x‖ - √(n : ℝ)) ^ 2)) (by fun_prop) hr2 ENNReal.ofReal_ne_top
  refine (measure_mono (Set.ofPred_subset_ofPred.mpr fun x hx => ?_)).trans
    (hm.trans (ENNReal.div_le_div_right hsq _))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs (‖x‖ - √(n : ℝ))]
  exact pow_le_pow_left₀ hr.le hx 2

/-- One universal constant gives shell concentration in every dimension for both the standard
Gaussian measure and the uniform measure on the isotropic cube. -/
example : ∃ C : ℝ, 0 < C ∧
    (∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 < r →
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) {x | r ≤ |‖x‖ - √(n : ℝ)|} ≤
        ENNReal.ofReal C ^ 2 / ENNReal.ofReal (r ^ 2)) ∧
    (∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 < r →
      ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin n)))
        {x | ∀ i : Fin n, |x i| ≤ √3} {x | r ≤ |‖x‖ - √(n : ℝ)|} ≤
        ENNReal.ofReal C ^ 2 / ENNReal.ofReal (r ^ 2)) := by
  obtain ⟨C, hC, h⟩ := klartagLehec2025_width_bound
  exact ⟨C, hC,
    fun n hn r hr => deviation_le (stdGaussian_isotropic_variance n hn).1 hr (h n hn),
    fun n hn r hr => deviation_le (uniformCube_isotropic_variance n hn).1 hr (h n hn)⟩

end MathlibExtTest.Probability.ThinShellBoundsKlartagLehec2025WidthBound
