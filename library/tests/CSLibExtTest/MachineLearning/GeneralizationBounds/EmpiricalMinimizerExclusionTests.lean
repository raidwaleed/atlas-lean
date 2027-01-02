/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.EmpiricalMinimizerExclusion
import Mathlib.Tactic.NormNum

/-!
# Tests for the exclusion of empirical minimizers

* The class of the two constant functions $0$ and $1$ on a point, with $f^* = 0$, one observation
  with response $0$ and $\rho = 1/2$: the constant $1$ has empirical excess risk $1 > 0$, so every
  empirical risk minimizer lies within $1/2$ of $f^*$.

The example assumes that the supplied predictor minimizes empirical risk over the class.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.EmpiricalMinimizerExclusionTests

open MeasureTheory Cslib.MachineLearning.PACLearning CSLibExt.MachineLearning.GeneralizationBounds

/-- On a point, with the class of the constants $0$ and $1$, $f^* = 0$, one observation with
response $0$ and $\rho = 1/2$, every empirical risk minimizer lies within $1/2$ of $f^*$. -/
example (fhat : Unit → ℝ) (hfhat : IsERM squaredLoss {0, 1} (fun _ : Fin 1 ↦ ((), (0 : ℝ))) fhat) :
    eLpNorm (fhat - 0) 2 (Measure.dirac ()) < ENNReal.ofReal (1 / 2) := by
  refine eLpNorm_sub_lt_of_isERM _ (by simp) _ (fun f hf hfar ↦ ?_) hfhat
  rcases hf with rfl | rfl
  · simp only [sub_self, eLpNorm_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hfar
    norm_num at hfar
  · simp [empiricalRisk, squaredLoss]

end CSLibExtTest.MachineLearning.GeneralizationBounds.EmpiricalMinimizerExclusionTests
