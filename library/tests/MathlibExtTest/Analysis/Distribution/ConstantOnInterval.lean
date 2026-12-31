/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.ConstantOnInterval
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The negative transpose and a purely imaginary constant distribution -/

open MeasureTheory Set TopologicalSpace
open MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
  (ComplexDistribution ComplexTest distributionDerivative)
open MathlibExt.Analysis.Distribution (apply_deriv_eq_zero_iff_exists_const)

variable {a b : ℝ}

local notation "Ω" => Opens.mk (Ioo a b) isOpen_Ioo

-- The zero derivative in the negative-transpose convention gives the same representation.
example (hab : a < b) (T : ComplexDistribution ℝ Ω)
    (h : distributionDerivative ℝ Ω 1 T = 0) :
    ∃ c : ℂ, ∀ φ : ComplexTest ℝ Ω, T φ = c * ∫ x in Ioo a b, φ x := by
  apply (apply_deriv_eq_zero_iff_exists_const hab T).mp
  intro φ
  exact neg_eq_zero.mp (DFunLike.congr_fun h φ)

-- Conversely, integration against the imaginary unit has zero distributional derivative.
example (hab : a < b) :
    let T : ComplexDistribution ℝ Ω := TestFunction.integralAgainstBilinCLM
      (ContinuousLinearMap.mul ℂ ℂ).flip volume (fun _ ↦ Complex.I)
    distributionDerivative ℝ Ω 1 T = 0 := by
  intro T
  have h : ∀ φ : ComplexTest ℝ Ω, T φ = Complex.I * ∫ x in Ioo a b, φ x := by
    intro φ
    have hi : LocallyIntegrableOn (fun _ : ℝ ↦ Complex.I) (Ioo a b) volume :=
      continuous_const.locallyIntegrable.locallyIntegrableOn _
    have hm : (∫ x in Ioo a b, φ x) = ∫ x, φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ φ.zero_on_compl hx
    rw [hm, ← integral_const_mul]
    exact TestFunction.integralAgainstBilinCLM_eq_integral hi
  ext φ
  exact neg_eq_zero.mpr ((apply_deriv_eq_zero_iff_exists_const hab T).mpr ⟨_, h⟩ φ)
