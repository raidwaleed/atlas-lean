/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.LinearTDMeanUpdate
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean linear TD(0) update

* One state that stays put, reward $1$, $\gamma = 1/2$ and the feature $e_0 \in \mathbb R^1$: the
  mean update at $\theta$ is the Bellman residual $1 - \theta_0/2$ times $e_0$, and it is the target
  minus the map of the expected TD(0) step.
* One state with the feature $e_0 \in \mathbb R^1$: $\Sigma = 1$, so $\omega = 1$ is allowed and
  the norm equivalence gives $\lVert V_\theta \rVert_D = \lVert \theta \rVert_2$.

The examples assume nothing; every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.LinearTDMeanUpdateTests

open Matrix MathlibExt.Probability.AbsoluteSpectralGap
  Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open scoped InnerProductSpace

-- The inner product with the first basis vector of `ℝ¹`.
private theorem inner_single (θ : EuclideanSpace ℝ (Fin 1)) :
    ⟪EuclideanSpace.single 0 1, θ⟫_ℝ = θ 0 := by
  simp [EuclideanSpace.inner_single_left]

-- The squared norm in `ℝ¹`.
private theorem norm_sq (θ : EuclideanSpace ℝ (Fin 1)) : ‖θ‖ ^ 2 = θ 0 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- One state that stays put, reward $1$, $\gamma = 1/2$ and the feature $e_0$: the mean update at
$\theta$ is $(1 - \theta_0/2) e_0$. -/
example (θ : EuclideanSpace ℝ (Fin 1)) :
    linearTDMeanUpdate (1 : Matrix Unit Unit ℝ) (fun _ ↦ 1) (fun _ _ ↦ 1) (1 / 2)
      (fun _ ↦ EuclideanSpace.single 0 1) θ = (1 - θ 0 / 2) • EuclideanSpace.single 0 1 := by
  rw [(linearTDMeanUpdate_eq (fun _ ↦ by simp) _ _ _ _ θ).1]
  simp only [Finset.univ_unique, Finset.sum_singleton, inner_single, one_apply_eq]
  congr 1
  ring

/-- One state that stays put, reward $1$, $\gamma = 1/2$ and the feature $e_0$: the mean update is
the target minus the map of the expected TD(0) step. -/
example (θ : EuclideanSpace ℝ (Fin 1)) :
    linearTDMeanUpdate (1 : Matrix Unit Unit ℝ) (fun _ ↦ 1) (fun _ _ ↦ 1) (1 / 2)
      (fun _ ↦ EuclideanSpace.single 0 1) θ =
    GradientTemporalDifference.tdTarget (fun _ : Unit ↦ EuclideanSpace.single 0 1) (fun _ ↦ 1)
        (fun s ↦ ∑ s', (1 : Matrix Unit Unit ℝ) s s' * 1) -
      GradientTemporalDifference.tdOp (1 : Matrix Unit Unit ℝ) (1 / 2)
        (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 1) θ :=
  linearTDMeanUpdate_eq_tdTarget_sub_tdOp (fun _ ↦ by simp) _ _ _ _ θ

/-- One state with the feature $e_0$: $\omega = 1$ is allowed, so
$\lVert V_\theta \rVert_D = \lVert \theta \rVert_2$. -/
example (θ : EuclideanSpace ℝ (Fin 1)) :
    √(weightedPairing (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ ⟪EuclideanSpace.single 0 1, θ⟫_ℝ)
      (fun _ ↦ ⟪EuclideanSpace.single 0 1, θ⟫_ℝ)) = ‖θ‖ := by
  have h := sqrt_mul_norm_le_and_le_norm (π := fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (by simp) (φ := fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ by simp) (ω := 1)
    (fun θ ↦ by simp [inner_single, norm_sq]) θ
  rw [Real.sqrt_one, one_mul] at h
  exact le_antisymm h.2 h.1

end CSLibExtTest.Algorithms.Lean.MDP.LinearTDMeanUpdateTests
