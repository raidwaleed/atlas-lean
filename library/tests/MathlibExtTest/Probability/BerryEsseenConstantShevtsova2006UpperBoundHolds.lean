/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseenConstantShevtsova2006UpperBoundHolds

/-! # Tests for Shevtsova's 2006 Berry–Esseen bound -/

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

namespace MathlibExtTest.Probability.BerryEsseenConstantShevtsova2006UpperBoundHolds

/-- The coefficient `0.7056` is admissible for every standardized law and sample size. -/
private theorem isAdmissible_shevtsova : IsAdmissible (7056 / 10000) :=
  (isAdmissible_iff_value_le _).2 BerryEsseenWanted.shevtsova2006UpperBound_holds

-- Every larger coefficient is admissible too.
example : IsAdmissible 0.71 := isAdmissible_mono isAdmissible_shevtsova (by norm_num)

-- The bound also holds for the constant of the two-point laws.
example : bernoulliValue ≤ 7056 / 10000 :=
  bernoulliValue_le_value.trans BerryEsseenWanted.shevtsova2006UpperBound_holds

-- Four fair signs: the distribution function of half their sum is within `0.3528` of normal.
example (x : ℝ) :
    |cdf (normalizedLaw symmetricBernoulliLaw 4) x - normalCDF x| ≤ 0.3528 := by
  have h := (pointwise_le_kolmogorovError symmetricBernoulliLaw 4 x).trans
    (isAdmissible_shevtsova _ symmetricBernoulli_isStandardized 4)
  have h4 : Real.sqrt ((4 : ℕ+).1 : ℝ) = 2 := by
    rw [show ((4 : ℕ+).1 : ℝ) = 2 ^ 2 by change ((4 : ℕ) : ℝ) = 2 ^ 2; norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [symmetricBernoulli_thirdMoment, h4] at h
  norm_num at h ⊢
  exact h

-- Ten thousand fair signs: the error is below `0.0071`, far from the trivial bound `1`.
example : kolmogorovError symmetricBernoulliLaw 10000 ≤ 0.0071 := by
  have h := isAdmissible_shevtsova _ symmetricBernoulli_isStandardized 10000
  have h4 : Real.sqrt ((10000 : ℕ+).1 : ℝ) = 100 := by
    rw [show ((10000 : ℕ+).1 : ℝ) = 100 ^ 2 by
      change ((10000 : ℕ) : ℝ) = 100 ^ 2; norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [symmetricBernoulli_thirdMoment, h4] at h
  exact h.trans (by norm_num)

-- The bound for independent identically distributed random variables on any probability space.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (h : IsIIDModel P X) (n : ℕ+) (x : ℝ) :
    |cdf (P.map (fun ω ↦ (∑ i ∈ Finset.range n.1, X i ω) /
        Real.sqrt (n.1 : ℝ))) x - normalCDF x| ≤
      7056 / 10000 * (∫ ω, |X 0 ω| ^ 3 ∂P) / Real.sqrt (n.1 : ℝ) :=
  iid_bound isAdmissible_shevtsova h n x

end MathlibExtTest.Probability.BerryEsseenConstantShevtsova2006UpperBoundHolds
