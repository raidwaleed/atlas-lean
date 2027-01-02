/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.MirrorAveraging
import Mathlib.Tactic.NormNum

/-!
# Tests for mirror averaging with uniform initial weights

* With $M = 2$ candidates, temperature $\beta = 1$ and the loss $Q(z, u) = z\,u_0$, after one
  observation $z = \log 2$ the weights are $1/3$ and $2/3$.
* With $M = 2$, the mirror average after two steps of the same loss and observations is
  $(5/12, 7/12)$, the mean of $(1/2, 1/2)$ and $(1/3, 2/3)$, and it lies in the simplex.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.MirrorAveragingTests

open Real CSLibExt.MachineLearning.GeneralizationBounds

-- The loss `z u₀`, which charges the first candidate only.
private noncomputable def firstLoss (z : ℝ) (u : Fin 2 → ℝ) : ℝ := z * u 0

-- After one observation `log 2`, the weights of the two candidates.
private theorem weights_one :
    mirrorWeight firstLoss 1 (fun _ ↦ log 2) 1 = ![1 / 3, 2 / 3] := by
  have h2 : exp (-log 2) = 1 / 2 := by rw [exp_neg, exp_log two_pos, one_div]
  funext j
  rw [mirrorWeight_eq]
  fin_cases j <;> simp [firstLoss, Fin.sum_univ_two, h2] <;> norm_num

/-- With $M = 2$, $\beta = 1$ and the loss $Q(z, u) = z\,u_0$, after one observation $z = \log 2$
the weights are $1/3$ and $2/3$. -/
example : mirrorWeight firstLoss 1 (fun _ ↦ log 2) 1 = ![1 / 3, 2 / 3] := weights_one

/-- With $M = 2$, $\beta = 1$ and the loss $Q(z, u) = z\,u_0$, the mirror average after two steps
of the observations $\log 2$ is $(5/12, 7/12)$, and it lies in the simplex. -/
example : mirrorAverage firstLoss 1 2 (fun _ ↦ log 2) = ![5 / 12, 7 / 12] ∧
    mirrorAverage firstLoss 1 2 (fun _ ↦ log 2) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) := by
  refine ⟨?_, mirrorAverage_mem two_pos⟩
  have h0 : mirrorWeight firstLoss 1 (fun _ ↦ log 2) 0 = ![1 / 2, 1 / 2] := by
    funext j
    rw [mirrorWeight_zero]
    fin_cases j <;> norm_num
  funext j
  simp only [mirrorAverage, Finset.sum_range_succ, Finset.sum_range_zero, h0, weights_one]
  fin_cases j <;> norm_num

end CSLibExtTest.MachineLearning.GeneralizationBounds.MirrorAveragingTests
