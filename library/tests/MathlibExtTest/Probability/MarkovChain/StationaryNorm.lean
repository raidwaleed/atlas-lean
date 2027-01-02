/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.StationaryNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the stationary norm

* A chain on three states that moves to the next state or stays, each with probability $1/2$, has
  the uniform stationary vector and is not reversible. For $v = (1, 0, 0)$ the squared stationary
  norm falls from $1/3$ to $1/6$, the loss is $1/6$, no power of the matrix increases the norm of
  $v$, and $|\sum_i \pi_i v_i (Pv)_i| \le 1/3$.

The examples assume nothing; every hypothesis is proved.
-/

namespace MathlibExtTest.Probability.MarkovChain.StationaryNorm

open Matrix Finset MathlibExt.Probability.AbsoluteSpectralGap

-- The chain that stays or moves to the next state, each with probability `1/2`.
private noncomputable def stayOrMove : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2; 1 / 2, 0, 1 / 2]

-- The uniform vector on three states.
private noncomputable def uniform : Fin 3 → ℝ := fun _ ↦ 1 / 3

-- The chain is stochastic.
private theorem stayOrMove_mem : stayOrMove ∈ rowStochastic ℝ (Fin 3) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [stayOrMove]
  · fin_cases i <;> simp [stayOrMove, Fin.sum_univ_three] <;> norm_num

-- The uniform vector is stationary.
private theorem uniform_stationary : uniform ᵥ* stayOrMove = uniform := by
  funext j
  fin_cases j <;> simp [vecMul, dotProduct, uniform, stayOrMove, Fin.sum_univ_three] <;> norm_num

/-- The chain is not reversible for the uniform vector: $1/3 \cdot 1/2 \ne 1/3 \cdot 0$. -/
example : uniform 0 * stayOrMove 0 1 ≠ uniform 1 * stayOrMove 1 0 := by
  norm_num [uniform, stayOrMove]

/-- For $v = (1, 0, 0)$ the squared stationary norm falls from $1/3$ to $1/6$, and the loss is the
weighted sum of squared deviations, $1/6$. -/
example : weightedPairing uniform ![1, 0, 0] ![1, 0, 0] = 1 / 3 ∧
    weightedPairing uniform (stayOrMove *ᵥ ![1, 0, 0]) (stayOrMove *ᵥ ![1, 0, 0]) = 1 / 6 ∧
    ∑ i, ∑ j, uniform i * stayOrMove i j * (![1, 0, 0] j - (stayOrMove *ᵥ ![1, 0, 0]) i) ^ 2 =
      1 / 6 := by
  have h := weightedPairing_sub_weightedPairing_mulVec stayOrMove_mem uniform_stationary
    ![1, 0, 0]
  have h1 : weightedPairing uniform ![1, 0, 0] ![1, 0, 0] = 1 / 3 := by
    simp [weightedPairing_eq_sum, uniform, Fin.sum_univ_three]
  have h2 : weightedPairing uniform (stayOrMove *ᵥ ![1, 0, 0]) (stayOrMove *ᵥ ![1, 0, 0]) =
      1 / 6 := by
    simp [weightedPairing_eq_sum, uniform, stayOrMove, Fin.sum_univ_three]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [← h, h1, h2]
  norm_num

/-- No power of the chain increases the stationary norm of $v = (1, 0, 0)$, whose stationary norm
is $1/\sqrt 3$. -/
example (n : ℕ) :
    √(weightedPairing uniform (stayOrMove ^ n *ᵥ ![1, 0, 0]) (stayOrMove ^ n *ᵥ ![1, 0, 0])) ≤
      √(1 / 3) := by
  have h1 : weightedPairing uniform ![1, 0, 0] ![1, 0, 0] = 1 / 3 := by
    simp [weightedPairing_eq_sum, uniform, Fin.sum_univ_three]
  rw [← h1]
  exact sqrt_weightedPairing_pow_mulVec_le (fun _ ↦ by norm_num [uniform]) stayOrMove_mem
    uniform_stationary n _

/-- For $v = (1, 0, 0)$, $|\sum_i \pi_i v_i (Pv)_i|$ is at most the squared stationary norm
$1/3$. -/
example : |weightedPairing uniform ![1, 0, 0] (stayOrMove *ᵥ ![1, 0, 0])| ≤ 1 / 3 := by
  have h1 : weightedPairing uniform ![1, 0, 0] ![1, 0, 0] = 1 / 3 := by
    simp [weightedPairing_eq_sum, uniform, Fin.sum_univ_three]
  rw [← h1]
  exact abs_weightedPairing_mulVec_le_of_stationary (fun _ ↦ by norm_num [uniform])
    stayOrMove_mem uniform_stationary _

end MathlibExtTest.Probability.MarkovChain.StationaryNorm
