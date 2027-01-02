/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.WeightedSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for weighted sums of squares under a stochastic matrix

* The matrix on two states with all entries $1/2$ and the signed weights $w = (2, -1)$: for
  $v = (1, 0)$ both sides of the identity are $1/4$.
* The same matrix, the weights $w = (1, 0)$, which are not stationary, and
  $v = (1, 0)$: the two sides of Jensen's inequality are $1/4$ and $1/2$.
* A rectangular matrix with one row $(1/2, 1/2)$, the weight $1$ and $x = (1, -1)$: Jensen's
  inequality for a matrix with nonnegative entries and unit row sums.

The examples assume nothing; every hypothesis is proved.
-/

namespace MathlibExtTest.Probability.MarkovChain.WeightedSquares

open Matrix Finset MathlibExt.Probability.WeightedSquares

-- The matrix with all entries `1/2`.
private noncomputable def avg : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 2

-- The averaging matrix is stochastic.
private theorem avg_mem : avg ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · norm_num [avg]
  · simp [avg]

/-- With the matrix of entries $1/2$, the signed weights $w = (2, -1)$ and $v = (1, 0)$, both
sides of the identity are $1/4$. -/
example : ∑ t, (∑ s, ![2, -1] s * avg s t) * ![1, 0] t ^ 2 -
      ∑ s, ![2, -1] s * (avg *ᵥ ![1, 0]) s ^ 2 = 1 / 4 ∧
    ∑ s, ∑ t, ![2, -1] s * avg s t * (![1, 0] t - (avg *ᵥ ![1, 0]) s) ^ 2 = 1 / 4 := by
  refine ⟨?_, ?_⟩ <;> simp [avg, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The identity for the matrix of entries $1/2$ and any weights and vector. -/
example (w v : Fin 2 → ℝ) :
    ∑ t, (∑ s, w s * avg s t) * v t ^ 2 - ∑ s, w s * (avg *ᵥ v) s ^ 2 =
      ∑ s, ∑ t, w s * avg s t * (v t - (avg *ᵥ v) s) ^ 2 :=
  sum_mul_sq_sub_sum_mul_mulVec_sq (fun i ↦ sum_row_of_mem_rowStochastic avg_mem i) w v

/-- With the matrix of entries $1/2$, the weights $w = (1, 0)$ and $v = (1, 0)$, the two sides of
Jensen's inequality are $1/4$ and $1/2$. -/
example : ∑ s, ![1, 0] s * (avg *ᵥ ![1, 0]) s ^ 2 = 1 / 4 ∧
    ∑ t, (∑ s, ![1, 0] s * avg s t) * ![1, 0] t ^ 2 = 1 / 2 ∧
    ∑ s, ![1, 0] s * (avg *ᵥ ![1, 0]) s ^ 2 ≤
      ∑ t, (∑ s, ![1, 0] s * avg s t) * ![1, 0] t ^ 2 := by
  refine ⟨?_, ?_, sum_mul_mulVec_sq_le avg_mem (fun s ↦ by fin_cases s <;> norm_num) _⟩ <;>
    norm_num [avg, mulVec, dotProduct, Fin.sum_univ_two]

/-- A rectangular matrix: one row $(1/2, 1/2)$ on two points, the weight $1$ and $x = (1, -1)$.
The row average is $0$, and Jensen's inequality reads $0 \le 1$. -/
example : ∑ s : Unit, (1 : ℝ) * (Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) *ᵥ ![1, -1] :
      Unit → ℝ) s ^ 2 ≤
    ∑ t : Fin 2, (∑ _s : Unit, (1 : ℝ) * (1 / 2 : ℝ)) * ![(1 : ℝ), -1] t ^ 2 :=
  sum_mul_mulVec_sq_le_of_nonneg (P := Matrix.of fun (_ : Unit) (_ : Fin 2) ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ by norm_num) (fun _ ↦ by simp) (fun _ ↦ zero_le_one) _

end MathlibExtTest.Probability.MarkovChain.WeightedSquares
