/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.KLDivBoundedDensity
import Mathlib.Tactic

/-!
# Tests for finite divergence under a domination

* A point mass against the fair coin: half the point mass lies below the fair coin, so the
  divergence is finite. This example assumes nothing: both measures are given explicitly.
-/

namespace MathlibExtTest.KLDivBoundedDensity

open MeasureTheory InformationTheory
open MathlibExt.InformationTheory.KLDivBoundedDensity
open scoped ENNReal NNReal

/-- The fair coin on the two Boolean values. -/
noncomputable abbrev fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false

/-- The fair coin is a probability measure. -/
instance isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ]
  rw [← two_smul ℝ≥0, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- The Kullback–Leibler divergence of the point mass at true from the fair coin on the two Boolean
values is finite. -/
example : klDiv (Measure.dirac true) fairCoin ≠ ∞ :=
  klDiv_ne_top_of_smul_le (c := 2⁻¹) (by norm_num) (Measure.le_add_right le_rfl)

end MathlibExtTest.KLDivBoundedDensity
