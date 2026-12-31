/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.LinearTDIterate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite-time bounds for linear TD(0) with independent observations

Linear TD(0) with independent stationary observations satisfies the one-step inequality of
`CSLibExt.MachineLearning.StochasticApproximation.LinearTDIterate`. Summing it, or iterating it,
gives three finite-time bounds on the distance to the zero $\theta^*$ of the mean direction, with
$\sigma^2 = \mathbb E \lVert h_{\theta^*}(O) \rVert_2^2$:

* `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.integral_avg_le_inv_sqrt_step`:
  with $\alpha_t = 1/\sqrt T$, the average $\bar\theta_T$ of the first $T$ iterates is within
  $(\lVert \theta_0 - \theta^* \rVert_2^2 + 2\sigma^2)/(\sqrt T (1 - \gamma))$ in the mean squared
  stationary norm.
* `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.integral_le_const_step`:
  with a constant step $\alpha$, the error decays like $e^{-\alpha(1 - \gamma)\omega T}$ up to
  $2\alpha\sigma^2/((1 - \gamma)\omega)$.
* `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.integral_le_inv_linear_step`:
  with $\alpha_t = \beta/(\lambda + t)$, the error is at most $\nu/(\lambda + T)$.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient
open scoped InnerProductSpace

namespace Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime

-- Iterating `u (t + 1) ≤ (1 - c) u t + b` with `0 < c ≤ 1`.
private theorem le_exp_of_step {u : ℕ → ℝ} {b c : ℝ} (hb : 0 ≤ b) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hu0 : 0 ≤ u 0) (hu : ∀ t, u (t + 1) ≤ (1 - c) * u t + b) (T : ℕ) :
    u T ≤ Real.exp (-(c * T)) * u 0 + b / c := by
  have hrec : ∀ t, u t ≤ (1 - c) ^ t * u 0 + b / c * (1 - (1 - c) ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc u (t + 1) ≤ (1 - c) * u t + b := hu t
        _ ≤ (1 - c) * ((1 - c) ^ t * u 0 + b / c * (1 - (1 - c) ^ t)) + b :=
            by gcongr
        _ = (1 - c) ^ (t + 1) * u 0 + b / c * (1 - (1 - c) ^ (t + 1)) := by
            field_simp
            ring
  have h1 : (1 - c) ^ T ≤ Real.exp (-(c * T)) := by
    calc (1 - c) ^ T ≤ Real.exp (-c) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) T
      _ = Real.exp (-(c * T)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h2 : 0 ≤ (1 - c) ^ T := pow_nonneg (by linarith) T
  have h3 : 0 ≤ b / c := div_nonneg hb hc0.le
  calc u T ≤ (1 - c) ^ T * u 0 + b / c * (1 - (1 - c) ^ T) := hrec T
    _ ≤ Real.exp (-(c * T)) * u 0 + b / c := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hu0]

-- Iterating `u (t + 1) ≤ (1 - 2 / (λ + t)) u t + B / (λ + t) ^ 2` with `λ ≥ 2`.
private theorem le_div_of_step {u : ℕ → ℝ} {lam B ν : ℝ} (hlam : 2 ≤ lam) (hν0 : 0 ≤ ν)
    (hB : B ≤ ν) (hu0 : lam * u 0 ≤ ν)
    (hu : ∀ t : ℕ, u (t + 1) ≤ (1 - 2 / (lam + t)) * u t + B / (lam + t) ^ 2) (T : ℕ) :
    u T ≤ ν / (lam + T) := by
  induction T with
  | zero =>
    rw [Nat.cast_zero, add_zero, le_div_iff₀ (by linarith), mul_comm]
    exact hu0
  | succ t ih =>
    have hx : 2 ≤ lam + t := by have := t.cast_nonneg (α := ℝ); linarith
    have hx0 : 0 < lam + t := by linarith
    have h1 : (1 - 2 / (lam + t)) * u t ≤ (1 - 2 / (lam + t)) * (ν / (lam + t)) :=
      mul_le_mul_of_nonneg_left ih (by rw [sub_nonneg, div_le_one hx0]; exact hx)
    have h2 : B / (lam + t) ^ 2 ≤ ν / (lam + t) ^ 2 :=
      div_le_div_of_nonneg_right hB (sq_nonneg _)
    have h3 : (1 - 2 / (lam + t)) * (ν / (lam + t)) + ν / (lam + t) ^ 2 ≤
        ν / (lam + ((t + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one]
      have e : (1 - 2 / (lam + t)) * (ν / (lam + t)) + ν / (lam + t) ^ 2 =
          (lam + t - 1) * ν / (lam + t) ^ 2 := by
        field_simp
        ring
      rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [hν0]
    linarith [hu t]

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- With features of norm at most `1`, probability weights and `d ≥ 1`, `ω ≤ 1`.
private theorem le_one_of_lower_bound (hd : 0 < d) {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a)
    (hπ1 : ∑ a, π a = 1) {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, ‖φ i‖ ≤ 1) {ω : ℝ}
    (hω : ∀ x, ω * ‖x‖ ^ 2 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2) : ω ≤ 1 := by
  have hx : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have h := hω (EuclideanSpace.single ⟨0, hd⟩ 1)
  rw [hx, one_pow, mul_one] at h
  refine h.trans ?_
  calc ∑ i, π i * ⟪φ i, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ ^ 2 ≤ ∑ i, π i * 1 :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          have h1 : |⟪φ i, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ| ≤ 1 := by
            refine (abs_real_inner_le_norm _ _).trans ?_
            rw [hx, mul_one]
            exact hφ i
          rw [← sq_abs]
          calc |⟪φ i, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ| ^ 2 ≤ 1 ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = 1 := one_pow 2) (hπ0 i)
    _ = 1 := by rw [← sum_mul, hπ1, one_mul]

-- The facts the three bounds use: the one-step inequality, `ω E‖e‖² ≤ E‖e‖_Σ²` and signs.
private theorem step_facts {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπP : π ᵥ* P = π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, ‖φ i‖ ≤ 1) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ∀ x, ω * ‖x‖ ^ 2 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2) {ν : Measure (S × ℝ × S)}
    [IsProbabilityMeasure ν] (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b)
    {rmax : ℝ} (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {θs : EuclideanSpace ℝ (Fin d)}
    (hθs : ∫ o, tdDirection γ φ θs o ∂ν = 0) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = ν) (α : ℕ → ℝ) (θ0 : EuclideanSpace ℝ (Fin d)) :
    (∀ t, 0 ≤ α t → α t ≤ (1 - γ) / 8 →
      ∫ w, ‖tdIterate γ φ α θ0 O (t + 1) w - θs‖ ^ 2 ∂μ ≤
        ∫ w, ‖tdIterate γ φ α θ0 O t w - θs‖ ^ 2 ∂μ -
          α t * (1 - γ) * ∫ w, ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2 ∂μ +
          2 * α t ^ 2 * ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν) ∧
    (∀ t, ω * ∫ w, ‖tdIterate γ φ α θ0 O t w - θs‖ ^ 2 ∂μ ≤
      ∫ w, ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2 ∂μ) ∧
    (∀ t, 0 ≤ ∫ w, ‖tdIterate γ φ α θ0 O t w - θs‖ ^ 2 ∂μ) ∧
    0 ≤ ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν ∧
    ∫ w, ‖tdIterate γ φ α θ0 O 0 w - θs‖ ^ 2 ∂μ = ‖θ0 - θs‖ ^ 2 := by
  refine ⟨fun t h0 h1 ↦ integral_tdIterate_succ_le hP hπ0 hπP hγ0 hγ1 hφ hω0 hω hν hr hθs hOm
    hind hlaw α θ0 t h0 h1, fun t ↦ ?_, fun t ↦ integral_nonneg fun w ↦ sq_nonneg _,
    integral_nonneg fun o ↦ sq_nonneg _, ?_⟩
  · have hi := integrable_tdIterate hOm hlaw hr hγ0 hγ1.le hφ α θ0 t hπ0 θs
    rw [← integral_const_mul]
    exact integral_mono (hi.1.const_mul ω) hi.2 fun w ↦ hω _
  · simp [tdIterate]

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- With no parameter coordinates every error is `0`.
private theorem integral_eq_zero_of_dim_zero (hd : d = 0) (μ : Measure Ω)
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (θs : EuclideanSpace ℝ (Fin d)) :
    ∫ w, ‖θ w - θs‖ ^ 2 ∂μ = 0 := by
  subst hd
  have h : ∀ w, θ w - θs = 0 := fun w ↦ by
    ext i
    exact Fin.elim0 i
  simp [h]

/-- **Finite-time bound for linear TD(0) with a constant step. Let $S$ be a finite set with
decidable equality and measurable singletons, $P$ a stochastic matrix on $S$, $\pi$ a probability
vector on $S$ with $\pi P = \pi$, $0 \le \gamma < 1$, features $\phi : S \to \mathbb R^d$ with
$\lVert \phi(i) \rVert_2 \le 1$,
$\lVert x \rVert_\Sigma^2 = \sum_i \pi_i \langle \phi(i), x \rangle^2$ and $\omega > 0$ with
$\lVert x \rVert_\Sigma^2 \ge \omega \lVert x \rVert_2^2$ for all $x$. Let $\nu$ be a law on
$S \times \mathbb R \times S$ under which $(i, j) = (a, b)$ with probability $\pi_a P_{ab}$ and
$|r| \le r_{\max}$ almost surely, $\theta^*$ the zero of the mean TD(0) direction and
$\sigma^2 = \mathbb E \lVert h_{\theta^*}(O) \rVert_2^2$. Let $O_0, O_1, \dots$ be independent
measurable observations, each with law $\nu$, under a probability measure, and $\theta_t$ the TD(0)
iterates from $\theta_0$ with the constant step $0 < \alpha \le (1 - \gamma)/8$. Then for every
$T \ge 0$,
$$\mathbb E \lVert \theta_T - \theta^* \rVert_2^2 \le e^{-\alpha(1 - \gamma)\omega T}
\lVert \theta_0 - \theta^* \rVert_2^2 + 2\alpha\sigma^2/((1 - \gamma)\omega)$$.**

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, in substance. -/
theorem integral_le_const_step {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (hπP : π ᵥ* P = π) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, ‖φ i‖ ≤ 1) {ω : ℝ}
    (hω0 : 0 < ω) (hω : ∀ x, ω * ‖x‖ ^ 2 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2)
    {ν : Measure (S × ℝ × S)} [IsProbabilityMeasure ν]
    (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b) {rmax : ℝ}
    (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {θs : EuclideanSpace ℝ (Fin d)}
    (hθs : ∫ o, tdDirection γ φ θs o ∂ν = 0) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = ν) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ (1 - γ) / 8)
    (θ0 : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ w, ‖tdIterate γ φ (fun _ ↦ α) θ0 O T w - θs‖ ^ 2 ∂μ ≤
      Real.exp (-(α * (1 - γ) * ω * T)) * ‖θ0 - θs‖ ^ 2 +
        2 * α * (∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν) / ((1 - γ) * ω) := by
  obtain ⟨hstep, hq, hu, hσ, hu0⟩ := step_facts hP hπ0 hπP hγ0 hγ1 hφ hω0 hω hν hr hθs hOm
    hind hlaw (fun _ ↦ α) θ0
  have hγ' : 0 < 1 - γ := by linarith
  have hσ' : 0 ≤ 2 * α * (∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν) / ((1 - γ) * ω) := by
    have := hσ
    positivity
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [integral_eq_zero_of_dim_zero hd]
    positivity
  have hω1 := le_one_of_lower_bound hd hπ0 hπ1 hφ hω
  set σ2 := ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν
  have hc0 : 0 < α * (1 - γ) * ω := by positivity
  have hc1 : α * (1 - γ) * ω ≤ 1 := by
    have : α * (1 - γ) ≤ 1 := by nlinarith
    calc α * (1 - γ) * ω ≤ 1 * 1 := mul_le_mul this hω1 hω0.le zero_le_one
      _ = 1 := one_mul 1
  have h := le_exp_of_step (u := fun t ↦ ∫ w, ‖tdIterate γ φ (fun _ ↦ α) θ0 O t w - θs‖ ^ 2 ∂μ)
    (b := 2 * α ^ 2 * σ2) (c := α * (1 - γ) * ω) (by positivity) hc0 hc1 (hu 0) (fun t ↦ by
      have h1 := hstep t hα0.le hα1
      have h2 := hq t
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ α * (1 - γ))]) T
  rw [hu0] at h
  convert h using 2
  field_simp

/-- **Finite-time bound for linear TD(0) with steps $\beta/(\lambda + t)$. With the hypotheses of
the constant-step bound, let $\beta = 2/((1 - \gamma)\omega)$,
$\lambda = 16/((1 - \gamma)^2\omega)$, and let $\theta_t$ be the TD(0) iterates from $\theta_0$ with
steps $\alpha_t = \beta/(\lambda + t)$. Then for every $T \ge 0$,
$\mathbb E \lVert \theta_T - \theta^* \rVert_2^2 \le \nu/(\lambda + T)$ with
$$\nu = \max\{8\sigma^2/((1 - \gamma)^2\omega^2),
16\lVert \theta_0 - \theta^* \rVert_2^2/((1 - \gamma)^2\omega)\}$$.**
In full, $\pi$ is a probability vector with $\pi P = \pi$ for a stochastic matrix $P$ on a finite
set $S$, $0 \le \gamma < 1$, $\lVert \phi(i) \rVert_2 \le 1$, $\omega > 0$ bounds
$\sum_i \pi_i \langle \phi(i), x \rangle^2 / \lVert x \rVert_2^2$ from below, the observations are
independent with the law $\nu$ of a stationary observation with bounded reward, $\theta^*$ is the
zero of the mean direction and $\sigma^2 = \mathbb E \lVert h_{\theta^*}(O) \rVert_2^2$.

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, in substance. -/
theorem integral_le_inv_linear_step {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (hπP : π ᵥ* P = π) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, ‖φ i‖ ≤ 1)
    {ω : ℝ} (hω0 : 0 < ω) (hω : ∀ x, ω * ‖x‖ ^ 2 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2)
    {ν : Measure (S × ℝ × S)} [IsProbabilityMeasure ν]
    (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b) {rmax : ℝ}
    (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {θs : EuclideanSpace ℝ (Fin d)}
    (hθs : ∫ o, tdDirection γ φ θs o ∂ν = 0) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = ν) (θ0 : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ w, ‖tdIterate γ φ (fun t ↦ 2 / ((1 - γ) * ω) / (16 / ((1 - γ) ^ 2 * ω) + t)) θ0 O T w -
        θs‖ ^ 2 ∂μ ≤
      max (8 * (∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν) / ((1 - γ) ^ 2 * ω ^ 2))
        (16 * ‖θ0 - θs‖ ^ 2 / ((1 - γ) ^ 2 * ω)) / (16 / ((1 - γ) ^ 2 * ω) + T) := by
  set α : ℕ → ℝ := fun t ↦ 2 / ((1 - γ) * ω) / (16 / ((1 - γ) ^ 2 * ω) + t) with hα
  obtain ⟨hstep, hq, hu, hσ, hu0⟩ := step_facts hP hπ0 hπP hγ0 hγ1 hφ hω0 hω hν hr hθs hOm
    hind hlaw α θ0
  set σ2 := ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν
  set lam := 16 / ((1 - γ) ^ 2 * ω) with hlam
  have hγ' : 0 < 1 - γ := by linarith
  have hlam0 : 0 < lam := by positivity
  have hν0 : 0 ≤ max (8 * σ2 / ((1 - γ) ^ 2 * ω ^ 2)) (16 * ‖θ0 - θs‖ ^ 2 / ((1 - γ) ^ 2 * ω)) :=
    le_max_of_le_right (by positivity)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [integral_eq_zero_of_dim_zero hd]
    positivity
  have hω1 := le_one_of_lower_bound hd hπ0 hπ1 hφ hω
  have hlam16 : 16 ≤ lam := by
    rw [hlam, le_div_iff₀ (by positivity)]
    have : (1 - γ) ^ 2 * ω ≤ 1 := by
      have h1 : (1 - γ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  -- the step sizes
  have hαt : ∀ t : ℕ, α t * ((1 - γ) * ω) = 2 / (lam + t) := fun t ↦ by
    rw [hα]
    have : 0 < lam + t := by positivity
    field_simp
  have hα0 : ∀ t, 0 ≤ α t := fun t ↦ by rw [hα]; positivity
  have hα1 : ∀ t : ℕ, α t ≤ (1 - γ) / 8 := fun t ↦ by
    have h1 : α t * ((1 - γ) * ω) ≤ 2 / lam := by
      rw [hαt]
      exact div_le_div_of_nonneg_left zero_le_two hlam0 (by linarith [t.cast_nonneg (α := ℝ)])
    have h2 : 2 / lam = (1 - γ) / 8 * ((1 - γ) * ω) := by
      rw [hlam]
      field_simp
      ring
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  refine le_div_of_step (u := fun t ↦ ∫ w, ‖tdIterate γ φ α θ0 O t w - θs‖ ^ 2 ∂μ)
    (B := 8 * σ2 / ((1 - γ) ^ 2 * ω ^ 2)) (by linarith) hν0 (le_max_left _ _) ?_ (fun t ↦ ?_) T
  · simp only [hu0]
    refine le_max_of_le_right (le_of_eq ?_)
    rw [hlam]
    ring
  · have h1 := hstep t (hα0 t) (hα1 t)
    have h2 := hq t
    have h3 : α t * (1 - γ) * ω * ∫ w, ‖tdIterate γ φ α θ0 O t w - θs‖ ^ 2 ∂μ ≤
        α t * (1 - γ) * ∫ w, ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2 ∂μ := by
      rw [mul_assoc (α t * (1 - γ))]
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (hα0 t) hγ'.le)
    have h4 : 2 * α t ^ 2 * σ2 = 8 * σ2 / ((1 - γ) ^ 2 * ω ^ 2) / (lam + t) ^ 2 := by
      have hαe : α t = 2 / (lam + t) / ((1 - γ) * ω) := by
        rw [← hαt t]
        field_simp
      rw [hαe]
      have : 0 < lam + t := by positivity
      field_simp
      ring
    have h5 : α t * (1 - γ) * ω = 2 / (lam + t) := by rw [← hαt t]; ring
    rw [h5] at h3
    rw [← h4]
    nlinarith

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- The squared stationary norm of an average is at most the average of the squared norms.
private theorem sum_inner_avg_sq_le {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a)
    (φ : S → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (θs : EuclideanSpace ℝ (Fin d)) :
    ∑ i, π i * ⟪φ i, (T : ℝ)⁻¹ • ∑ t ∈ range T, θ t - θs⟫_ℝ ^ 2 ≤
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ∑ i, π i * ⟪φ i, θ t - θs⟫_ℝ ^ 2 := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have havg : (T : ℝ)⁻¹ • ∑ t ∈ range T, θ t - θs = (T : ℝ)⁻¹ • ∑ t ∈ range T, (θ t - θs) := by
    rw [sum_sub_distrib, sum_const, card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hT'.ne', one_smul]
  rw [havg, sum_comm, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hR : (T : ℝ)⁻¹ * ∑ t ∈ range T, π i * ⟪φ i, θ t - θs⟫_ℝ ^ 2 =
      π i * ((T : ℝ)⁻¹ * ∑ t ∈ range T, ⟪φ i, θ t - θs⟫_ℝ ^ 2) := by
    rw [← mul_sum]
    ring
  rw [hR, inner_smul_right, inner_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hπ0 i)
  have h := sq_sum_le_card_mul_sum_sq (s := range T) (f := fun t ↦ ⟪φ i, θ t - θs⟫_ℝ)
  rw [card_range] at h
  rw [mul_pow, inv_pow]
  calc ((T : ℝ) ^ 2)⁻¹ * (∑ t ∈ range T, ⟪φ i, θ t - θs⟫_ℝ) ^ 2
      ≤ ((T : ℝ) ^ 2)⁻¹ * (T * ∑ t ∈ range T, ⟪φ i, θ t - θs⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (T : ℝ)⁻¹ * ∑ t ∈ range T, ⟪φ i, θ t - θs⟫_ℝ ^ 2 := by
        field_simp

/-- **Finite-time bound for averaged linear TD(0) with steps $1/\sqrt T$. With the hypotheses of the
constant-step bound, except that $\pi$ is only assumed to have nonnegative entries (it sums to $1$
by the other hypotheses), let $T \ge (8/(1 - \gamma))^2$, let $\theta_t$ be the TD(0) iterates from
$\theta_0$ with steps $\alpha_t = 1/\sqrt T$ for $t < T$, and
$\bar\theta_T = \frac1T \sum_{t < T} \theta_t$. Then
$$\mathbb E \lVert \bar\theta_T - \theta^* \rVert_\Sigma^2
\le (\lVert \theta_0 - \theta^* \rVert_2^2 + 2\sigma^2)/(\sqrt T (1 - \gamma))$$,
with $\lVert x \rVert_\Sigma^2 = \sum_i \pi_i \langle \phi(i), x \rangle^2$.** In full, $\pi$ has
nonnegative entries and $\pi P = \pi$ for a stochastic matrix $P$ on a finite set $S$,
$0 \le \gamma < 1$, $\lVert \phi(i) \rVert_2 \le 1$, $\omega > 0$ bounds
$\lVert x \rVert_\Sigma^2 / \lVert x \rVert_2^2$ from below, the observations are independent with
the law $\nu$ of a stationary observation with bounded reward, $\theta^*$ is the zero of the mean
direction and $\sigma^2 = \mathbb E \lVert h_{\theta^*}(O) \rVert_2^2$. The steps after $T$ are not
used.

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, in substance. -/
theorem integral_avg_le_inv_sqrt_step {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a) (hπP : π ᵥ* P = π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, ‖φ i‖ ≤ 1) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ∀ x, ω * ‖x‖ ^ 2 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2) {ν : Measure (S × ℝ × S)}
    [IsProbabilityMeasure ν] (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b)
    {rmax : ℝ} (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {θs : EuclideanSpace ℝ (Fin d)}
    (hθs : ∫ o, tdDirection γ φ θs o ∂ν = 0) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = ν) {T : ℕ} (hT : (8 / (1 - γ)) ^ 2 ≤ T) {α : ℕ → ℝ}
    (hα : ∀ t < T, α t = 1 / √T) (θ0 : EuclideanSpace ℝ (Fin d)) :
    ∫ w, ∑ i, π i * ⟪φ i, (T : ℝ)⁻¹ • ∑ t ∈ range T, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2 ∂μ ≤
      (‖θ0 - θs‖ ^ 2 + 2 * ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν) / (√T * (1 - γ)) := by
  obtain ⟨hstep, -, hu, hσ, hu0⟩ := step_facts hP hπ0 hπP hγ0 hγ1 hφ hω0 hω hν hr hθs hOm
    hind hlaw α θ0
  set σ2 := ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν
  have hγ' : 0 < 1 - γ := by linarith
  have h8 : 8 / (1 - γ) ≤ √T := by
    calc 8 / (1 - γ) = √((8 / (1 - γ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √T := Real.sqrt_le_sqrt hT
  have hTpos : 0 < T := by
    have h64 : (1 : ℝ) ≤ (8 / (1 - γ)) ^ 2 := by
      have : (1 : ℝ) ≤ 8 / (1 - γ) := by rw [le_div_iff₀ hγ']; linarith
      nlinarith
    exact_mod_cast (show (0 : ℝ) < T by linarith)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hTpos
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 hT'
  have hss : √(T : ℝ) * √(T : ℝ) = T := Real.mul_self_sqrt hT'.le
  have ha1 : 1 / √(T : ℝ) ≤ (1 - γ) / 8 := by
    rw [div_le_div_iff₀ hs (by norm_num)]
    rw [div_le_iff₀ hγ'] at h8
    linarith
  have ha0 : 0 ≤ 1 / √(T : ℝ) := by positivity
  -- summing the one-step inequality
  have hsum : ∀ n ≤ T, 1 / √(T : ℝ) * (1 - γ) * ∑ t ∈ range n,
      ∫ w, ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2 ∂μ ≤
      ‖θ0 - θs‖ ^ 2 - ∫ w, ‖tdIterate γ φ α θ0 O n w - θs‖ ^ 2 ∂μ +
        2 * n * (1 / √(T : ℝ)) ^ 2 * σ2 := by
    intro n hn
    induction n with
    | zero => simp [hu0]
    | succ n ih =>
      have h1 := hstep n (by rw [hα n (by omega)]; exact ha0)
        (by rw [hα n (by omega)]; exact ha1)
      rw [hα n (by omega)] at h1
      rw [sum_range_succ, mul_add]
      have := ih (by omega)
      push_cast
      linarith
  have hQ := hsum T le_rfl
  have hTa : 2 * (T : ℝ) * (1 / √(T : ℝ)) ^ 2 * σ2 = 2 * σ2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hT'.le]
    field_simp
  rw [hTa] at hQ
  have huT := hu T
  -- the average
  have hint : ∀ t, Integrable
      (fun w ↦ ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2) μ := fun t ↦
    (integrable_tdIterate hOm hlaw hr hγ0 hγ1.le hφ α θ0 t hπ0 θs).2
  have hJ : ∫ w, ∑ i, π i * ⟪φ i, (T : ℝ)⁻¹ • ∑ t ∈ range T, tdIterate γ φ α θ0 O t w -
      θs⟫_ℝ ^ 2 ∂μ ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T,
        ∫ w, ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun t _ ↦ hint t, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun w ↦
      sum_nonneg fun i _ ↦ mul_nonneg (hπ0 i) (sq_nonneg _))
      ((integrable_finsetSum _ fun t _ ↦ hint t).const_mul _) (ae_of_all _ fun w ↦ ?_)
    exact sum_inner_avg_sq_le hπ0 φ hTpos (fun t ↦ tdIterate γ φ α θ0 O t w) θs
  refine hJ.trans ?_
  set Q := ∑ t ∈ range T, ∫ w, ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - θs⟫_ℝ ^ 2 ∂μ
  rw [inv_mul_eq_div, div_le_div_iff₀ hT' (by positivity)]
  have hQ' : (1 - γ) * Q ≤ (‖θ0 - θs‖ ^ 2 + 2 * σ2) * √(T : ℝ) := by
    have := mul_le_mul_of_nonneg_left (show 1 / √(T : ℝ) * (1 - γ) * Q ≤
      ‖θ0 - θs‖ ^ 2 + 2 * σ2 by linarith) hs.le
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hQ' hs.le]

end Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime
