/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.LinearTDPseudoGradient
import Mathlib.Tactic.NormNum

/-!
# Tests for the pseudo-gradient property of linear TD(0)

One state that stays put, reward $1$, $\gamma = 1/2$ and the feature $e_0 \in \mathbb R^1$, so that
the observation is always $((), 1, ())$:
* the mean direction has its only zero at $\theta^* = 2 e_0$;
* the direction at $\theta$ has squared norm at most $8(\theta_0 - 2)^2$.

The examples assume nothing; every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.LinearTDPseudoGradientTests

open Matrix MeasureTheory Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient
open scoped InnerProductSpace

-- The observation that never changes.
private noncomputable abbrev obs : Measure (Unit × ℝ × Unit) := Measure.dirac ((), 1, ())

-- The feature `e₀`.
private noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

-- The inner product with `e₀`.
private theorem inner_e0 (θ : EuclideanSpace ℝ (Fin 1)) : ⟪e0, θ⟫_ℝ = θ 0 := by
  simp [EuclideanSpace.inner_single_left]

-- The direction at `θ` for the only observation.
private theorem tdDirection_obs (θ : EuclideanSpace ℝ (Fin 1)) :
    tdDirection (1 / 2) (fun _ : Unit ↦ e0) θ ((), 1, ()) = (1 - θ 0 / 2) • e0 := by
  rw [tdDirection, inner_e0]
  congr 1
  ring

-- The conclusion of `tdDirection_spec` for the only observation.
private theorem spec :
    (∃! θs, ∫ O, tdDirection (1 / 2) (fun _ : Unit ↦ e0) θs O ∂obs = 0) ∧
    ∀ θs, ∫ O, tdDirection (1 / 2) (fun _ : Unit ↦ e0) θs O ∂obs = 0 → ∀ θ,
      (1 - 1 / 2) * ∑ i : Unit, (fun _ ↦ (1 : ℝ)) i * ⟪e0, θ - θs⟫_ℝ ^ 2 ≤
        ⟪θs - θ, ∫ O, tdDirection (1 / 2) (fun _ : Unit ↦ e0) θ O ∂obs⟫_ℝ ∧
      ∫ O, ‖tdDirection (1 / 2) (fun _ : Unit ↦ e0) θ O‖ ^ 2 ∂obs ≤
        2 * ∫ O, ‖tdDirection (1 / 2) (fun _ : Unit ↦ e0) θs O‖ ^ 2 ∂obs +
          8 * ∑ i : Unit, (fun _ ↦ (1 : ℝ)) i * ⟪e0, θ - θs⟫_ℝ ^ 2 :=
  tdDirection_spec (P := (1 : Matrix Unit Unit ℝ)) ((rowStochastic ℝ Unit).one_mem)
    (π := fun _ ↦ 1) (fun _ ↦ zero_le_one) (vecMul_one _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (φ := fun _ ↦ e0) (fun _ ↦ by simp) one_pos
    (fun x ↦ by simp [inner_e0, EuclideanSpace.norm_sq_eq]) (ν := obs)
    (fun a b ↦ by
      rw [measureReal_def, Measure.dirac_apply_of_mem (by simp [Subsingleton.elim a ()])]
      simp) (rmax := 1)
    (by rw [obs, ae_dirac_eq]; simp)

/-- The mean direction has its only zero at $\theta^* = 2 e_0$. -/
example (θs : EuclideanSpace ℝ (Fin 1))
    (h : ∫ O, tdDirection (1 / 2) (fun _ : Unit ↦ e0) θs O ∂obs = 0) : θs = (2 : ℝ) • e0 := by
  have h2 : ∫ O, tdDirection (1 / 2) (fun _ : Unit ↦ e0) ((2 : ℝ) • e0) O ∂obs = 0 := by
    rw [obs, integral_dirac, tdDirection_obs]
    simp
  exact spec.1.unique h h2

/-- The direction at $\theta$ has squared norm at most $8(\theta_0 - 2)^2$. -/
example (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖tdDirection (1 / 2) (fun _ : Unit ↦ e0) θ ((), 1, ())‖ ^ 2 ≤ 8 * (θ 0 - 2) ^ 2 := by
  have h2 : ∫ O, tdDirection (1 / 2) (fun _ : Unit ↦ e0) ((2 : ℝ) • e0) O ∂obs = 0 := by
    rw [obs, integral_dirac, tdDirection_obs]
    simp
  have h := (spec.2 _ h2 θ).2
  rw [obs, integral_dirac, integral_dirac, tdDirection_obs, tdDirection_obs] at h
  rw [tdDirection_obs]
  simpa [inner_e0] using h

end CSLibExtTest.MachineLearning.StochasticApproximation.LinearTDPseudoGradientTests
