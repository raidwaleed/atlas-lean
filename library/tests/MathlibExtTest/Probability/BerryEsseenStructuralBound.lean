/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Moments
import MathlibExt.Probability.BerryEsseenConstant
import MathlibExt.Probability.BerryEsseenStructuralBound
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the structural Berry–Esseen bound of Korolev and Shevtsova

The bound is applied to an arbitrary standardized i.i.d. sequence, to the fair coin and to a skewed
two-point law with third absolute moment `41 / 15`. As a consequence the Berry–Esseen constant is at
most `0.5129`.
-/

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant BerryEsseenWanted

namespace MathlibExtTest.Probability.BerryEsseenStructuralBound

/-- The proposition is the inequality for the Kolmogorov error of every standardized law. -/
theorem error_le {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (n : ℕ+) :
    kolmogorovError μ n ≤ 34445 / 100000 * (thirdMoment μ + 489 / 1000) / √(n.1 : ℝ) :=
  korolevShevtsova2009Structural_holds μ hμ n

/-- The bound for an arbitrary standardized i.i.d. sequence. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} (h : IsIIDModel P X)
    (n : ℕ+) (x : ℝ) :
    |cdf (P.map fun ω ↦ (∑ i ∈ Finset.range n.1, X i ω) / √(n.1 : ℝ)) x - normalCDF x| ≤
      34445 / 100000 * ((∫ ω, |X 0 ω| ^ 3 ∂P) + 489 / 1000) / √(n.1 : ℝ) := by
  rw [← h.thirdMoment_eq, h.normalizedLaw_eq n]
  exact (pointwise_le_kolmogorovError _ n x).trans (error_le h.standardizedLaw n)

/-- The third absolute moment is at least `1`, so the Berry–Esseen constant is at most `0.5129`. -/
example : value ≤ 5129 / 10000 :=
  value_le_of_isAdmissible fun μ hμ n => (error_le hμ n).trans <|
    div_le_div_of_nonneg_right
      (by linarith [BerryEsseen.VanBeek.third_moment_ge_one hμ]) (Real.sqrt_nonneg _)

theorem sqrt_hundred : √((100 : ℕ+).1 : ℝ) = 10 := by
  rw [show (100 : ℕ+).1 = 10 ^ 2 from rfl, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  norm_num

/-- For 100 tosses of a fair coin the Kolmogorov error is at most `0.0513`. -/
example : kolmogorovError symmetricBernoulliLaw 100 ≤ 513 / 10000 := by
  have h := error_le symmetricBernoulli_isStandardized 100
  rw [symmetricBernoulli_thirdMoment, sqrt_hundred] at h
  exact h.trans (by norm_num)

/-- The law with mass `1 / 10` at `3` and mass `9 / 10` at `-1 / 3`. -/
noncomputable def skewed : Measure ℝ := Ber(3, -1 / 3, ⟨1 / 10, by norm_num, by norm_num⟩)

theorem integral_skewed (f : ℝ → ℝ) :
    ∫ x, f x ∂skewed = 1 / 10 * f 3 + 9 / 10 * f (-1 / 3) := by
  rw [skewed, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  norm_num

theorem skewed_isStandardized : IsStandardizedLaw skewed := by
  have hP : IsProbabilityMeasure skewed := by unfold skewed; infer_instance
  have hm : ∫ x, x ∂skewed = 0 := by rw [integral_skewed]; norm_num
  refine ⟨hP, hm, ?_, (memLp_three_iff_integrable_absCube _).2 (integrable_bernoulliMeasure _ _ _ _)⟩
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq, hm, sub_zero]
  rw [integral_skewed]; norm_num

theorem thirdMoment_skewed : thirdMoment skewed = 41 / 15 := by
  rw [thirdMoment, integral_skewed]
  norm_num [abs_of_pos, abs_of_neg]

/-- For 100 summands with the skewed law the Kolmogorov error is at most `0.111`. The upper bound
`0.4395` for the Berry–Esseen constant only gives `0.1201…`. -/
example : kolmogorovError skewed 100 ≤ 111 / 1000 := by
  have h := error_le skewed_isStandardized 100
  rw [thirdMoment_skewed, sqrt_hundred] at h
  exact h.trans (by norm_num)

end MathlibExtTest.Probability.BerryEsseenStructuralBound
