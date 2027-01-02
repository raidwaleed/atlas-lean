/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.LambdaReturnOperator
import Mathlib.Tactic.NormNum

/-!
# Tests for the λ-return operator

* One state with reward $1$ and $\gamma = 1/2$: the discounted value is $J^* = 2$, the λ-return
  of $J = 0$ at $\lambda = 1/2$ is $(1 - 1/4)^{-1} = 4/3$, and $J^*$ is fixed for every
  $0 \le \lambda \le 1$.

The examples assume $0 \le \lambda \le 1$ where they say so; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.LambdaReturnOperatorTests

open Matrix Cslib.Algorithms.Lean.MarkovDecision.Simplex

-- The only stochastic matrix on one state.
private theorem one_mem : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ rowStochastic ℝ (Fin 1) :=
  (rowStochastic ℝ (Fin 1)).one_mem

-- The entries of the identity matrix on one state.
private theorem one_apply' (i j : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = 1 := by
  rw [Subsingleton.elim i j, one_apply_eq]

-- The discounted value of the reward `1` on one state with `γ = 1/2` is `2`.
private theorem mrpValue_one :
    mrpValue (1 : Matrix (Fin 1) (Fin 1) ℝ) one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (fun _ ↦ 1) = fun _ ↦ 2 := by
  rw [mrpValue_const]
  funext s
  norm_num

/-- One state with reward $1$ and $\gamma = 1/2$: the λ-return of $J = 0$ at $\lambda = 1/2$ is
$4/3$. -/
example : lambdaReturnOperator (1 : Matrix (Fin 1) (Fin 1) ℝ) one_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) (fun _ _ ↦ 1)
    (fun _ ↦ 0) = fun _ ↦ 4 / 3 := by
  have h := ((lambdaReturnOperator_spec one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (fun _ _ ↦ 1) (c := fun _ ↦ 1)
    (fun i ↦ by simp [one_apply'])).2.2.1
    (1 / 2) (by norm_num) (by norm_num)).2 (fun _ ↦ 0)
  have hinv : (1 - (1 / 2 * (1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (4 / 3 : ℝ) • 1 := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_assoc, mul_sub, mul_one, mul_smul_comm, mul_one, smul_sub, smul_smul]
    norm_num [← sub_smul]
  rw [hinv, sub_eq_iff_eq_add] at h
  rw [h]
  funext i
  simp [mulVec, dotProduct, one_apply']

/-- One state with reward $1$ and $\gamma = 1/2$: the discounted value $2$ is fixed by the
λ-return for every $0 \le \lambda \le 1$. -/
example (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    lambdaReturnOperator (1 : Matrix (Fin 1) (Fin 1) ℝ) one_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) lam (fun _ _ ↦ 1)
      (fun _ ↦ 2) = fun _ ↦ 2 := by
  have h := (lambdaReturnOperator_spec one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (fun _ _ ↦ 1) (c := fun _ ↦ 1)
    (fun i ↦ by simp [one_apply'])).2.2.2.1
    lam hl0 hl1
  rwa [mrpValue_one] at h

end CSLibExtTest.Algorithms.Lean.MDP.LambdaReturnOperatorTests
