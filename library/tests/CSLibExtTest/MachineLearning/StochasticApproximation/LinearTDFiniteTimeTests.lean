/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.LinearTDFiniteTime
import Mathlib.Tactic.NormNum

/-!
# Tests for the finite-time bounds of linear TD(0)

One state that stays put, reward $1$, $\gamma = 1/2$ and the feature $e_0 \in \mathbb R^1$, so that
every observation is $((), 1, ())$, the zero of the mean direction is $\theta^* = 2e_0$ and
$\sigma^2 = 0$:
* with a constant step $0 < \alpha \le 1/16$, $\mathbb E \lVert \theta_T - \theta^* \rVert_2^2 \le
  e^{-\alpha T/2} \lVert \theta_0 - \theta^* \rVert_2^2$;
* with steps $4/(64 + t)$, $\mathbb E \lVert \theta_T - \theta^* \rVert_2^2 \le
  64 \lVert \theta_0 - \theta^* \rVert_2^2/(64 + T)$;
* with $T \ge 256$ and steps $1/\sqrt T$, the average of the first $T$ iterates satisfies
  $\mathbb E \lVert \bar\theta_T - \theta^* \rVert_\Sigma^2 \le
  2\lVert \theta_0 - \theta^* \rVert_2^2/\sqrt T$.

The examples assume measurable observations $O_0, O_1, \dots$, independent under a probability
measure and each with the law of the observation $((), 1, ())$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.LinearTDFiniteTimeTests

open Matrix MeasureTheory ProbabilityTheory Finset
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

-- The direction at `2 e₀` vanishes.
private theorem tdDirection_zero (O : Unit × ℝ × Unit) (hO : O = ((), 1, ())) :
    tdDirection (1 / 2) (fun _ : Unit ↦ e0) ((2 : ℝ) • e0) O = 0 := by
  subst hO
  simp [tdDirection, inner_e0]
  norm_num

-- `2 e₀` is the zero of the mean direction, and `σ² = 0`.
private theorem mean_zero :
    ∫ o, tdDirection (1 / 2) (fun _ : Unit ↦ e0) ((2 : ℝ) • e0) o ∂obs = 0 := by
  rw [obs, integral_dirac, tdDirection_zero _ rfl]

private theorem sigma_zero :
    ∫ o, ‖tdDirection (1 / 2) (fun _ : Unit ↦ e0) ((2 : ℝ) • e0) o‖ ^ 2 ∂obs = 0 := by
  rw [obs, integral_dirac, tdDirection_zero _ rfl]
  simp

-- The law of the observation gives the state and next state with probability `1`.
private theorem obs_pair (a b : Unit) : obs.real {p | p.1 = a ∧ p.2.2 = b} = 1 * 1 := by
  rw [measureReal_def, Measure.dirac_apply_of_mem (by simp [Subsingleton.elim a ()])]
  simp

private theorem obs_reward : ∀ᵐ o ∂obs, |o.2.1| ≤ 1 := by
  rw [obs, ae_dirac_eq]
  simp

private theorem lower_bound (x : EuclideanSpace ℝ (Fin 1)) :
    1 * ‖x‖ ^ 2 ≤ ∑ i : Unit, (fun _ ↦ (1 : ℝ)) i * ⟪e0, x⟫_ℝ ^ 2 := by
  simp [inner_e0, EuclideanSpace.norm_sq_eq]

/-- With a constant step $0 < \alpha \le 1/16$ the error decays like $e^{-\alpha T/2}$. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → Unit × ℝ × Unit} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = obs) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 16)
    (θ0 : EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    ∫ w, ‖tdIterate (1 / 2) (fun _ ↦ e0) (fun _ ↦ α) θ0 O T w - (2 : ℝ) • e0‖ ^ 2 ∂μ ≤
      Real.exp (-(α * (1 - 1 / 2) * 1 * T)) * ‖θ0 - (2 : ℝ) • e0‖ ^ 2 := by
  have h := integral_le_const_step (P := (1 : Matrix Unit Unit ℝ))
    ((rowStochastic ℝ Unit).one_mem) (π := fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp)
    (vecMul_one _) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (φ := fun _ ↦ e0) (fun _ ↦ by simp) one_pos lower_bound obs_pair obs_reward mean_zero
    hOm hind hlaw hα0 (by linarith) θ0 T
  rwa [sigma_zero, mul_zero, zero_div, add_zero] at h

/-- With steps $4/(64 + t)$ the error is at most
$64 \lVert \theta_0 - \theta^* \rVert_2^2/(64 + T)$. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → Unit × ℝ × Unit} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = obs) (θ0 : EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    ∫ w, ‖tdIterate (1 / 2) (fun _ ↦ e0)
        (fun t ↦ 2 / ((1 - 1 / 2) * 1) / (16 / ((1 - 1 / 2) ^ 2 * 1) + t)) θ0 O T w -
        (2 : ℝ) • e0‖ ^ 2 ∂μ ≤ 64 * ‖θ0 - (2 : ℝ) • e0‖ ^ 2 / (64 + T) := by
  have h := integral_le_inv_linear_step (P := (1 : Matrix Unit Unit ℝ))
    ((rowStochastic ℝ Unit).one_mem) (π := fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp)
    (vecMul_one _) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (φ := fun _ ↦ e0) (fun _ ↦ by simp) one_pos lower_bound obs_pair obs_reward mean_zero
    hOm hind hlaw θ0 T
  rw [sigma_zero] at h
  convert h using 1
  rw [mul_zero, zero_div, max_eq_right (by positivity)]
  norm_num
  ring

/-- With $T \ge 256$ and steps $1/\sqrt T$ the average of the iterates is within
$2 \lVert \theta_0 - \theta^* \rVert_2^2/\sqrt T$ in the mean squared stationary norm. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → Unit × ℝ × Unit} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = obs) {T : ℕ} (hT : 256 ≤ T) (θ0 : EuclideanSpace ℝ (Fin 1)) :
    ∫ w, ∑ i : Unit, (fun _ ↦ (1 : ℝ)) i * ⟪e0, (T : ℝ)⁻¹ • ∑ t ∈ range T,
        tdIterate (1 / 2) (fun _ ↦ e0) (fun _ ↦ 1 / √T) θ0 O t w - (2 : ℝ) • e0⟫_ℝ ^ 2 ∂μ ≤
      2 * ‖θ0 - (2 : ℝ) • e0‖ ^ 2 / √T := by
  have h := integral_avg_le_inv_sqrt_step (P := (1 : Matrix Unit Unit ℝ))
    ((rowStochastic ℝ Unit).one_mem) (π := fun _ ↦ 1) (fun _ ↦ zero_le_one) (vecMul_one _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (φ := fun _ ↦ e0)
    (fun _ ↦ by simp) one_pos lower_bound obs_pair obs_reward mean_zero hOm hind hlaw
    (T := T) (by norm_num; exact_mod_cast hT) (α := fun _ ↦ 1 / √T) (fun _ _ ↦ rfl) θ0
  rw [sigma_zero, mul_zero, add_zero] at h
  convert h using 1
  field_simp
  ring

end CSLibExtTest.MachineLearning.StochasticApproximation.LinearTDFiniteTimeTests
