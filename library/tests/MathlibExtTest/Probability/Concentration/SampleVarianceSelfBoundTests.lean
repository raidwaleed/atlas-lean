/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Concentration.SampleVarianceSelfBound

/-!
# Tests for the drop of the sample variance when one entry is deleted

* For the two numbers $0$ and $1$, deleting $0$ lowers twice the divide-by-$2$ sample variance by
  $\frac{2}{1} (0 - \frac12)^2 = \frac12$.
* For the three numbers $0, 1, 1$, deleting $0$ lowers three times the divide-by-$3$ sample
  variance by $\frac{3}{2} (0 - \frac23)^2 = \frac23$, all of it: the other two numbers are equal.

Every hypothesis is proved.
-/

namespace MathlibExtTest.Probability.SampleVarianceSelfBoundTests

open MathlibExt.Probability.FiniteProbability Finset

/-- Deleting $0$ from the numbers $0, 1$ lowers twice their sample variance by $1/2$. -/
example : (2 : ℕ) * sampleVar ![(0 : ℝ), 1] -
    ((2 : ℕ) - 1) * sampleVar (fun j : {j : Fin 2 // j ≠ 0} ↦ ![(0 : ℝ), 1] j) = 1 / 2 := by
  rw [mul_sampleVar_sub_sampleVar_deleted le_rfl, sampleMean_eq_sum_div]
  simp [Fin.sum_univ_two]
  norm_num

/-- Deleting $0$ from the numbers $0, 1, 1$ lowers three times their sample variance by $2/3$. -/
example : (3 : ℕ) * sampleVar ![(0 : ℝ), 1, 1] -
    ((3 : ℕ) - 1) * sampleVar (fun j : {j : Fin 3 // j ≠ 0} ↦ ![(0 : ℝ), 1, 1] j) = 2 / 3 := by
  rw [mul_sampleVar_sub_sampleVar_deleted (by norm_num), sampleMean_eq_sum_div]
  simp [Fin.sum_univ_three]
  norm_num

end MathlibExtTest.Probability.SampleVarianceSelfBoundTests
