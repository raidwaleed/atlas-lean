/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ProjectedTDFixedPoint
import Mathlib.Tactic.NormNum

/-!
# Tests for the projected TD(λ) fixed point

* One state with reward $1$, $\gamma = 1/2$ and the single feature $1$: the span is everything, so
  the projection is the identity, and the error bound forces the projected TD(1/2) fixed point to
  predict the discounted value $2$ exactly.
* For the same process and every $0 \le \lambda \le 1$, exactly one parameter is a fixed point.

The first example assumes that $r$ satisfies the fixed-point equation, and the second assumes
$0\le\lambda\le1$. All other hypotheses are proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ProjectedTDFixedPointTests

open Matrix MathlibExt.Probability.AbsoluteSpectralGap
  Cslib.Algorithms.Lean.MarkovDecision.Simplex


-- The weight `1` is stationary.
private theorem stationary : (fun _ ↦ (1 : ℝ)) ᵥ* (1 : Matrix (Fin 1) (Fin 1) ℝ) = fun _ ↦ 1 :=
  vecMul_one _

-- The single feature `1` is independent.
private theorem indep : ∀ u, (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u = 0 → u = 0 := fun u h ↦ by
  rwa [one_mulVec] at h

-- The projection onto the whole space is the identity.
private theorem projection_eq :
    weightedProjection (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) = 1 := by
  simp [weightedProjection]

/-- One state with reward $1$, $\gamma = 1/2$ and the single feature $1$: the projected TD(1/2)
fixed point predicts the discounted value $2$ exactly. -/
example (r : Fin 1 → ℝ) (hr : (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ r =
    weightedProjection (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) *ᵥ
      lambdaReturnOperator 1 (rowStochastic ℝ (Fin 1)).one_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) (fun _ _ ↦ 1)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ r)) :
    r = fun _ ↦ 2 := by
  have h := ((projected_td_fixedPoint (rowStochastic ℝ (Fin 1)).one_mem
    (fun _ ↦ one_pos) stationary indep
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (fun _ _ ↦ 1)
    (c := fun _ ↦ 1) (fun i ↦ by
      simpa only [mul_one] using
        (sum_row_of_mem_rowStochastic (rowStochastic ℝ (Fin 1)).one_mem i).symm)).2 r hr).1
  simp only [mrpValue_const, projection_eq, show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h
  simp only [one_mulVec, sub_self] at h
  have h0 : weightedPairing (fun _ ↦ (1 : ℝ)) (r - fun _ ↦ 2) (r - fun _ ↦ 2) = 0 := by
    have hz : weightedPairing (fun _ ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) 0 = 0 := by
      simp [weightedPairing_eq_sum]
    rw [hz, Real.sqrt_zero, mul_zero] at h
    exact (Real.sqrt_eq_zero (weightedPairing_self_nonneg (fun _ ↦ zero_le_one) _)).1
      (le_antisymm h (Real.sqrt_nonneg _))
  funext i
  rw [Subsingleton.elim i 0]
  simp [weightedPairing_eq_sum] at h0
  linarith

/-- For one state with reward $1$, $\gamma = 1/2$, the single feature $1$ and every
$0 \le \lambda \le 1$, exactly one parameter is a projected TD(λ) fixed point. -/
example (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ∃! r : Fin 1 → ℝ, (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ r =
      weightedProjection (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) *ᵥ
        lambdaReturnOperator 1 (rowStochastic ℝ (Fin 1)).one_mem
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) lam (fun _ _ ↦ 1)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ r) :=
  (projected_td_fixedPoint (rowStochastic ℝ (Fin 1)).one_mem
    (fun _ ↦ one_pos) stationary indep
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hl0 hl1 (fun _ _ ↦ 1)
    (c := fun _ ↦ 1) (fun i ↦ by
      simpa only [mul_one] using
        (sum_row_of_mem_rowStochastic (rowStochastic ℝ (Fin 1)).one_mem i).symm)).1

end CSLibExtTest.Algorithms.Lean.MDP.ProjectedTDFixedPointTests
