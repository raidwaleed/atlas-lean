/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.LinearTDIterate
import Mathlib.Tactic.NormNum

/-!
# Tests for one step of linear TD(0)

One state that stays put, reward $1$, $\gamma = 1/2$ and the feature $e_0 \in \mathbb R^1$, so that
every observation is $((), 1, ())$ and the zero of the mean direction is $\theta^* = 2e_0$:
* the first iterate is $\theta_0 + \alpha_0 (1 - (\theta_0)_0/2) e_0$;
* for $0 \le \alpha_t \le 1/16$ the mean squared error does not increase from $t$ to $t + 1$.

The second example assumes measurable observations $O_0, O_1, \dots$, independent under a
probability measure and each with the law of the observation $((), 1, ())$; every other
hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.LinearTDIterateTests

open Matrix MeasureTheory ProbabilityTheory
  Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient
  Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime
open scoped InnerProductSpace

-- The observation that never changes.
private noncomputable abbrev obs : Measure (Unit × ℝ × Unit) := Measure.dirac ((), 1, ())

-- The feature `e₀`.
private noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

-- The inner product with `e₀`.
private theorem inner_e0 (θ : EuclideanSpace ℝ (Fin 1)) : ⟪e0, θ⟫_ℝ = θ 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- The first iterate is $\theta_0 + \alpha_0 (1 - (\theta_0)_0/2) e_0$. -/
example {Ω : Type*} (O : ℕ → Ω → Unit × ℝ × Unit) (hO : ∀ t w, O t w = ((), 1, ()))
    (α : ℕ → ℝ) (θ0 : EuclideanSpace ℝ (Fin 1)) (w : Ω) :
    tdIterate (1 / 2) (fun _ ↦ e0) α θ0 O 1 w = θ0 + α 0 • (1 - θ0 0 / 2) • e0 := by
  simp only [tdIterate, tdDirection, hO, inner_e0]
  congr 2
  ring

/-- For $0 \le \alpha_t \le 1/16$ the mean squared error does not increase. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → Unit × ℝ × Unit} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = obs) (α : ℕ → ℝ) (θ0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ)
    (hα0 : 0 ≤ α t) (hα1 : α t ≤ 1 / 16) :
    ∫ w, ‖tdIterate (1 / 2) (fun _ ↦ e0) α θ0 O (t + 1) w - (2 : ℝ) • e0‖ ^ 2 ∂μ ≤
      ∫ w, ‖tdIterate (1 / 2) (fun _ ↦ e0) α θ0 O t w - (2 : ℝ) • e0‖ ^ 2 ∂μ := by
  have hzero : ∀ O : Unit × ℝ × Unit, O = ((), 1, ()) →
      tdDirection (1 / 2) (fun _ : Unit ↦ e0) ((2 : ℝ) • e0) O = 0 := fun O hO ↦ by
    subst hO
    simp [tdDirection, inner_e0]
    norm_num
  have h := integral_tdIterate_succ_le (P := (1 : Matrix Unit Unit ℝ))
    ((rowStochastic ℝ Unit).one_mem) (π := fun _ ↦ 1) (fun _ ↦ zero_le_one) (vecMul_one _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (φ := fun _ ↦ e0)
    (fun _ ↦ by simp) one_pos (fun x ↦ by simp [inner_e0, EuclideanSpace.norm_sq_eq])
    (ν := obs) (fun a b ↦ by
      rw [measureReal_def, Measure.dirac_apply_of_mem (by simp [Subsingleton.elim a ()])]
      simp) (rmax := 1) (by rw [obs, ae_dirac_eq]; simp)
    (by rw [obs, integral_dirac, hzero _ rfl]) hOm hind hlaw α θ0 t hα0 (by linarith)
  rw [obs, integral_dirac, hzero _ rfl, norm_zero] at h
  have hq : 0 ≤ ∫ w, ∑ i : Unit, (fun _ ↦ (1 : ℝ)) i *
      ⟪e0, tdIterate (1 / 2) (fun _ ↦ e0) α θ0 O t w - (2 : ℝ) • e0⟫_ℝ ^ 2 ∂μ :=
    integral_nonneg fun w ↦ by positivity
  nlinarith [mul_nonneg hα0 hq]

end CSLibExtTest.MachineLearning.StochasticApproximation.LinearTDIterateTests
