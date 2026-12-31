/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ProjectedLambdaReturn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the projected λ-return

* Two states that swap at every step, with the uniform stationary vector and the single constant
  feature: the weighted projection averages, so it sends $(1, 0)$ to $(1/2, 1/2)$.
* For the same chain, every transition reward, $\gamma = 1/2$ and $\lambda = 1/2$, the λ-return
  contracts the stationary norm by $\beta = 1/3$.
* With no features the weighted projection is $0$.

The examples assume nothing; every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ProjectedLambdaReturnTests

open Matrix MathlibExt.Probability.AbsoluteSpectralGap
  Cslib.Algorithms.Lean.MarkovDecision.Simplex

-- The chain on two states that swaps at every step.
private def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

-- The uniform vector on two states.
private noncomputable def uniform : Fin 2 → ℝ := fun _ ↦ 1 / 2

-- The single constant feature.
private def constant : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 1

-- The swap is stochastic.
private theorem swap_mem : swap ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swap]
  · fin_cases i <;> simp [swap]

-- The uniform vector is positive and stationary.
private theorem uniform_pos : ∀ s, 0 < uniform s := fun _ ↦ by norm_num [uniform]

-- The uniform vector is stationary for the swap chain.
private theorem uniform_stationary : uniform ᵥ* swap = uniform := by
  funext j
  fin_cases j <;> simp [vecMul, dotProduct, uniform, swap]

-- The constant feature is linearly independent.
private theorem constant_indep : ∀ u, constant *ᵥ u = 0 → u = 0 := by
  intro u hu
  funext k
  have h := congrFun hu 0
  simp [constant, mulVec, dotProduct] at h
  rw [Subsingleton.elim k 0]
  exact h

/-- With the single constant feature and uniform weights, the weighted projection averages: it
sends $(1, 0)$ to $(1/2, 1/2)$. -/
example : weightedProjection constant uniform *ᵥ ![1, 0] = ![1 / 2, 1 / 2] := by
  have hG : constantᵀ * diagonal uniform * constant = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, constant, uniform, diagonal]
  rw [weightedProjection, hG, inv_one, Matrix.mul_one]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Matrix.mul_apply, constant, uniform, diagonal]

/-- For the swap chain, the constant feature, any transition reward, $\gamma = 1/2$ and
$\lambda = 1/2$, the λ-return contracts the stationary norm by $\beta = 1/3$. -/
example (g : Fin 2 → Fin 2 → ℝ) (J K : Fin 2 → ℝ) :
    √(weightedPairing uniform
      (lambdaReturnOperator swap swap_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) g J -
        lambdaReturnOperator swap swap_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) g K)
      (lambdaReturnOperator swap swap_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) g J -
        lambdaReturnOperator swap swap_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) g K)) ≤
      1 / 3 * √(weightedPairing uniform (J - K) (J - K)) := by
  have h := ((projected_lambdaReturn_contraction swap_mem uniform_pos uniform_stationary
    constant_indep (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) g).2.2.2.2.1 J K).2
  norm_num at h ⊢
  exact h

/-- With no features the weighted projection is $0$. -/
example (Φ : Matrix (Fin 2) (Fin 0) ℝ) : weightedProjection Φ uniform = 0 :=
  (projected_lambdaReturn_contraction swap_mem uniform_pos uniform_stationary
    (Φ := Φ) (fun u _ ↦ Subsingleton.elim u 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl zero_le_one (fun _ _ ↦ 0)).2.2.1 inferInstance

end CSLibExtTest.Algorithms.Lean.MDP.ProjectedLambdaReturnTests
