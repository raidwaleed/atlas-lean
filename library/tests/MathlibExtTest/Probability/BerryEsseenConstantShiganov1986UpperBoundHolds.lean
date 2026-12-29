/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseenConstantShiganov1986UpperBoundHolds

/-!
# Tests for Shiganov's upper bound for the Berry--Esseen constant
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

namespace MathlibExtTest.Probability.BerryEsseenConstantShiganov1986UpperBoundHolds

/-- The bound sharpens the coefficient `42` of the general theorem to one below `1`. -/
example : value < 1 :=
  lt_of_le_of_lt BerryEsseenWanted.shiganov1986UpperBound_holds (by norm_num)

/-- The coefficient `0.7655` is admissible for every standardized law and sample size. -/
example : IsAdmissible (7655 / 10000) :=
  (isAdmissible_iff_value_le _).2 BerryEsseenWanted.shiganov1986UpperBound_holds

/-- The coefficient also bounds the constant of the two-point laws. -/
example : bernoulliValue ≤ 7655 / 10000 :=
  bernoulliValue_le_value.trans BerryEsseenWanted.shiganov1986UpperBound_holds

/-- For one hundred fair signs the Kolmogorov error is at most `0.07655`. -/
example : kolmogorovError symmetricBernoulliLaw ⟨100, by norm_num⟩ ≤ 7655 / 100000 := by
  have h := (isAdmissible_iff_value_le _).2 BerryEsseenWanted.shiganov1986UpperBound_holds
    symmetricBernoulliLaw symmetricBernoulli_isStandardized ⟨100, by norm_num⟩
  have hs : √((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [symmetricBernoulli_thirdMoment] at h
  change _ ≤ 7655 / 10000 * 1 / √((100 : ℕ) : ℝ) at h
  rw [hs] at h
  exact h.trans (by norm_num)

universe u

/-- The bound for the normalized sums of an arbitrary standardized i.i.d. sequence. -/
example {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (h : IsIIDModel P X) (n : ℕ+) (x : ℝ) :
    |cdf (P.map (fun ω ↦ (∑ i ∈ Finset.range n.1, X i ω) / √(n.1 : ℝ))) x - normalCDF x| ≤
      7655 / 10000 * (∫ ω, |X 0 ω| ^ 3 ∂P) / √(n.1 : ℝ) :=
  iid_bound ((isAdmissible_iff_value_le _).2 BerryEsseenWanted.shiganov1986UpperBound_holds) h n x

end MathlibExtTest.Probability.BerryEsseenConstantShiganov1986UpperBoundHolds
