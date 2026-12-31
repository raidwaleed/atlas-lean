/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SignVectorCorrelation
import Mathlib.Tactic

/-!
# Tests for the correlation tail of independent sign vectors

* $n = 2$: the sign vectors $(1, -1)$ and $(-1, 1)$ give opposite normalized vectors, with inner
  product $-1$; the vectors $(1, 1)$ and $(1, -1)$ give orthogonal ones.
* $n = 200$, $\gamma = 1/2$: for independent uniform sign vectors the probability that
  $|\langle u, v \rangle| \ge 1/2$ is at most $2 e^{-25}$.
* $\gamma = 2$: the event $|\langle u, v \rangle| \ge 2$ is empty.

The second example assumes that the two sign vectors are independent and uniform, as the theorem
does; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.SignVectorCorrelationTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Rademacher
open scoped InnerProductSpace

/-- The sign vectors $(1, -1)$ and $(-1, 1)$ give opposite normalized vectors. -/
example : normalizedSignVector ![false, true] = -normalizedSignVector ![true, false] := by
  have h := (one_le_abs_inner_normalizedSignVector_iff (n := 2) (by norm_num) ![true, false]
    ![false, true]).1 (by
      rw [inner_normalizedSignVector]
      simp [Fin.sum_univ_two,
        MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign]
      norm_num)
  rcases h with h | h
  · have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simp [normalizedSignVector,
      MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign] at h2
    have h3 : (0 : ℝ) < (√2)⁻¹ := by positivity
    rw [neg_div, one_div] at h2
    linarith [h2]
  · exact h

/-- The sign vectors $(1, 1)$ and $(1, -1)$ give orthogonal normalized vectors. -/
example : ⟪normalizedSignVector ![true, true], normalizedSignVector ![true, false]⟫_ℝ = 0 := by
  rw [inner_normalizedSignVector]
  simp [Fin.sum_univ_two, MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign]

/-- For independent uniform sign vectors of length $200$, the probability that the inner product of
the normalized vectors is at least $1/2$ in absolute value is at most $2 e^{-25}$. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε δ : Ω → Fin 200 → Bool} (hε : HasLaw ε (uniformOn Set.univ) μ)
    (hδ : HasLaw δ (uniformOn Set.univ) μ) (hεδ : IndepFun ε δ μ) :
    μ.real {ω | 1 / 2 ≤ |⟪normalizedSignVector (ε ω), normalizedSignVector (δ ω)⟫_ℝ|} ≤
      2 * Real.exp (-25) := by
  have h := (measureReal_le_abs_inner_le hε hδ hεδ (by norm_num : (0 : ℝ) < 1 / 2)).2
  refine h.trans (le_of_eq ?_)
  norm_num

/-- The inner product of two normalized sign vectors is never $2$ or more in absolute value. -/
example (n : ℕ) (x y : Fin n → Bool) :
    ¬ 2 ≤ |⟪normalizedSignVector x, normalizedSignVector y⟫_ℝ| := by
  have := abs_inner_normalizedSignVector_le_one x y
  linarith

end CSLibExtTest.MachineLearning.SignVectorCorrelationTests
