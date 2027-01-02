/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GradientTemporalDifference
public import MathlibExt.Probability.MarkovChain.StationaryNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The mean direction of linear TD(0) is a pseudo-gradient

Linear TD(0) moves its parameter $\theta \in \mathbb R^d$ along the direction
$h_\theta(O) = (r + \gamma \langle \phi(j), \theta \rangle - \langle \phi(i), \theta \rangle)
\phi(i)$ of an observation $O = (i, r, j)$ of a state, a reward and a next state. For a stationary
observation the mean direction $\bar h(\theta)$ has exactly one zero $\theta^*$, it points towards
$\theta^*$ with strength $(1 - \gamma)\lVert \theta - \theta^* \rVert_\Sigma^2$, and its second
moment grows at most like $\lVert \theta - \theta^* \rVert_\Sigma^2$. So $-\bar h$ behaves like the
gradient of a strongly convex function, although it is in general not a gradient.

* `Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient.tdDirection`: the
  direction $h_\theta(O)$.
* `Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient.tdDirection_spec`: the
  zero $\theta^*$ and the two bounds.
* `Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient.norm_tdDirection_le` and
  `Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient.integrable_tdDirection`:
  a bound on $h_\theta$ and its integrability when the reward is bounded.

The chain need not be reversible: the bound
$|\sum_i \pi_i v_i (Pv)_i| \le \sum_i \pi_i v_i^2$ comes from
`MathlibExt.Probability.MarkovChain.StationaryNorm`. The linear part of the mean direction is the
expected update map `tdOp` of `CSLibExt.Algorithms.Lean.MDP.GradientTemporalDifference`.

## References

* J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning
  with linear function approximation*, Operations Research 69(3) (2021), 950–973,
  <https://doi.org/10.1287/opre.2020.2024>.
-/

@[expose] public section

open Finset Matrix MeasureTheory MathlibExt.Probability.AbsoluteSpectralGap
open Cslib.Algorithms.Lean.MarkovDecision.GradientTemporalDifference (tdOp tdDir)
open scoped InnerProductSpace

namespace Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient

variable {S : Type*} [Fintype S] {d : ℕ}

/-- **TD(0) direction. For a set $S$, a discount $\gamma \in \mathbb R$, features
$\phi : S \to \mathbb R^d$, a parameter $\theta \in \mathbb R^d$ and an observation
$O = (i, r, j) \in S \times \mathbb R \times S$ of a state, a reward and a next state, the TD(0)
direction is
$$h_\theta(O) = (r + \gamma \langle \phi(j), \theta \rangle -
\langle \phi(i), \theta \rangle)\phi(i)$$.**

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, §3; introduced here, as notation. -/
noncomputable def tdDirection (γ : ℝ) (φ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (O : S × ℝ × S) : EuclideanSpace ℝ (Fin d) :=
  (O.2.1 + γ * ⟪φ O.2.2, θ⟫_ℝ - ⟪φ O.1, θ⟫_ℝ) • φ O.1

-- The pairing `⟨x, A x⟩` of the expected update map `A` in terms of the predictions
-- `v a = ⟨φ a, x⟩`.
private theorem inner_tdOp_self (P : Matrix S S ℝ) (π : S → ℝ) (γ : ℝ)
    (φ : S → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, tdOp P γ φ π x⟫_ℝ = weightedPairing π (fun a ↦ ⟪φ a, x⟫_ℝ) (fun a ↦ ⟪φ a, x⟫_ℝ) -
      γ * weightedPairing π (fun a ↦ ⟪φ a, x⟫_ℝ) (P *ᵥ fun a ↦ ⟪φ a, x⟫_ℝ) := by
  simp only [tdOp, tdDir, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sum, real_inner_smul_right, inner_sub_left, sum_inner,
    real_inner_smul_left, weightedPairing_eq_sum, mulVec, dotProduct, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [real_inner_comm x (φ a), sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ ↦ by ring

-- Coercivity: `⟨x, A x⟩ ≥ (1 - γ) ‖x‖_Σ²`, without reversibility.
private theorem sub_mul_le_inner_tdOp [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a) (hπP : π ᵥ* P = π) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (φ : S → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (1 - γ) * ∑ a, π a * ⟪φ a, x⟫_ℝ ^ 2 ≤ ⟪x, tdOp P γ φ π x⟫_ℝ := by
  rw [inner_tdOp_self]
  have h1 := abs_weightedPairing_mulVec_le_of_stationary hπ0 hP hπP (fun a ↦ ⟪φ a, x⟫_ℝ)
  have h2 : weightedPairing π (fun a ↦ ⟪φ a, x⟫_ℝ) (fun a ↦ ⟪φ a, x⟫_ℝ) =
      ∑ a, π a * ⟪φ a, x⟫_ℝ ^ 2 := by
    rw [weightedPairing_eq_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [h2] at h1 ⊢
  have h3 := (abs_le.1 h1).2
  nlinarith

variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Fintype S] in
-- The set of observations with given state and next state is measurable.
private theorem measurableSet_pair (a b : S) :
    MeasurableSet {p : S × ℝ × S | p.1 = a ∧ p.2.2 = b} :=
  (measurable_fst (measurableSet_singleton a)).inter
    (measurable_snd.snd (measurableSet_singleton b))

-- The mean of a function of the state and the next state of a stationary observation.
private theorem integral_comp_pair {P : Matrix S S ℝ} {π : S → ℝ} {ν : Measure (S × ℝ × S)}
    [IsProbabilityMeasure ν] (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : S → S → E) :
    ∫ p, g p.1 p.2.2 ∂ν = ∑ a, ∑ b, (π a * P a b) • g a b := by
  have hdec : (fun p : S × ℝ × S ↦ g p.1 p.2.2) = fun p ↦
      ∑ a, ∑ b, {q : S × ℝ × S | q.1 = a ∧ q.2.2 = b}.indicator (fun _ ↦ g a b) p := by
    funext p
    rw [Finset.sum_eq_single p.1 (fun a _ ha ↦ sum_eq_zero fun b _ ↦ Set.indicator_of_notMem
        (fun (h : p ∈ {q : S × ℝ × S | q.1 = a ∧ q.2.2 = b}) ↦ ha h.1.symm) _)
        (fun h ↦ absurd (mem_univ _) h),
      Finset.sum_eq_single p.2.2 (fun b _ hb ↦ Set.indicator_of_notMem
        (fun (h : p ∈ {q : S × ℝ × S | q.1 = p.1 ∧ q.2.2 = b}) ↦ hb h.2.symm) _)
        (fun h ↦ absurd (mem_univ _) h),
      Set.indicator_of_mem (show p ∈ {q : S × ℝ × S | q.1 = p.1 ∧ q.2.2 = p.2.2} from ⟨rfl, rfl⟩)]
  have hint : ∀ a b, Integrable
      ({q : S × ℝ × S | q.1 = a ∧ q.2.2 = b}.indicator (fun _ ↦ g a b)) ν := fun a b ↦
    Integrable.indicator (integrable_const (g a b)) (measurableSet_pair a b)
  rw [hdec, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint a b]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_pair a b), hν]

omit [Fintype S] in
-- The TD(0) direction is measurable in the observation.
private theorem measurable_tdDirection [Countable S] (γ : ℝ) (φ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : Measurable (tdDirection γ φ θ) :=
  ((measurable_snd.fst.add (measurable_const.mul
    ((measurable_of_countable fun s ↦ ⟪φ s, θ⟫_ℝ).comp measurable_snd.snd))).sub
    ((measurable_of_countable fun s ↦ ⟪φ s, θ⟫_ℝ).comp measurable_fst)).smul
    ((measurable_of_countable φ).comp measurable_fst)

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **For a set $S$, $0 \le \gamma \le 1$, features $\phi : S \to \mathbb R^d$ with
$\lVert \phi(s) \rVert_2 \le 1$, a parameter $\theta \in \mathbb R^d$ and an observation
$O = (i, r, j)$, the TD(0) direction satisfies
$\lVert h_\theta(O) \rVert_2 \le |r| + 2 \lVert \theta \rVert_2$.**

Source: derived here. -/
theorem norm_tdDirection_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, ‖φ s‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin d))
    (O : S × ℝ × S) : ‖tdDirection γ φ θ O‖ ≤ |O.2.1| + 2 * ‖θ‖ := by
  have hi : |⟪φ O.1, θ⟫_ℝ| ≤ ‖θ‖ :=
    (abs_real_inner_le_norm _ _).trans
      (by nlinarith [hφ O.1, norm_nonneg θ, norm_nonneg (φ O.1)])
  have hj : |⟪φ O.2.2, θ⟫_ℝ| ≤ ‖θ‖ :=
    (abs_real_inner_le_norm _ _).trans
      (by nlinarith [hφ O.2.2, norm_nonneg θ, norm_nonneg (φ O.2.2)])
  rw [tdDirection, norm_smul, Real.norm_eq_abs]
  have hc : |O.2.1 + γ * ⟪φ O.2.2, θ⟫_ℝ - ⟪φ O.1, θ⟫_ℝ| ≤ |O.2.1| + 2 * ‖θ‖ := by
    have h1 := abs_sub (O.2.1 + γ * ⟪φ O.2.2, θ⟫_ℝ) ⟪φ O.1, θ⟫_ℝ
    have h2 := abs_add_le O.2.1 (γ * ⟪φ O.2.2, θ⟫_ℝ)
    have h3 : |γ * ⟪φ O.2.2, θ⟫_ℝ| ≤ ‖θ‖ := by
      rw [abs_mul, abs_of_nonneg hγ0]
      nlinarith [abs_nonneg ⟪φ O.2.2, θ⟫_ℝ]
    linarith
  calc |O.2.1 + γ * ⟪φ O.2.2, θ⟫_ℝ - ⟪φ O.1, θ⟫_ℝ| * ‖φ O.1‖
      ≤ (|O.2.1| + 2 * ‖θ‖) * 1 :=
        mul_le_mul hc (hφ O.1) (norm_nonneg _) (by positivity)
    _ = |O.2.1| + 2 * ‖θ‖ := mul_one _

omit [Fintype S] in
/-- **For a countable set $S$ with its discrete measurable structure, a probability measure $\nu$
on $S \times \mathbb R \times S$ under which the reward is at most $r_{\max}$ in absolute value
almost surely, $0 \le \gamma \le 1$, features $\phi : S \to \mathbb R^d$ with
$\lVert \phi(s) \rVert_2 \le 1$ and $\theta \in \mathbb R^d$, the TD(0) direction $h_\theta$
and its squared norm are integrable under $\nu$.**

Source: derived here. -/
theorem integrable_tdDirection [Countable S] {ν : Measure (S × ℝ × S)}
    [IsProbabilityMeasure ν]
    {rmax : ℝ} (hr : ∀ᵐ O ∂ν, |O.2.1| ≤ rmax) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, ‖φ s‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (tdDirection γ φ θ) ν ∧ Integrable (fun O ↦ ‖tdDirection γ φ θ O‖ ^ 2) ν := by
  have hm := measurable_tdDirection γ φ θ
  have hb : ∀ᵐ O ∂ν, ‖tdDirection γ φ θ O‖ ≤ rmax + 2 * ‖θ‖ := hr.mono fun O hO ↦
    (norm_tdDirection_le hγ0 hγ1 hφ θ O).trans (by linarith)
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable _ hb, ?_⟩
  refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable ((rmax + 2 * ‖θ‖) ^ 2) ?_
  filter_upwards [hb] with O hO
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hO 2

omit [Fintype S] in
-- A function of the state and the next state is integrable.
private theorem integrable_comp_pair [Finite S] {ν : Measure (S × ℝ × S)}
    [IsProbabilityMeasure ν] (g : S → S → ℝ) :
    Integrable (fun O : S × ℝ × S ↦ g O.1 O.2.2) ν := by
  have := Fintype.ofFinite S
  have hm : Measurable fun O : S × ℝ × S ↦ g O.1 O.2.2 :=
    (measurable_of_countable fun q : S × S ↦ g q.1 q.2).comp
      (measurable_fst.prodMk measurable_snd.snd)
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ a, ∑ b, ‖g a b‖) (ae_of_all _ fun O ↦ ?_)
  calc ‖g O.1 O.2.2‖ ≤ ∑ b, ‖g O.1 b‖ :=
        single_le_sum (f := fun b ↦ ‖g O.1 b‖) (fun _ _ ↦ norm_nonneg _) (mem_univ _)
    _ ≤ ∑ a, ∑ b, ‖g a b‖ :=
        single_le_sum (f := fun a ↦ ∑ b, ‖g a b‖)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ _)

-- The mean direction is `b - A θ`, with `b` the mean of `r φ(i)` and `A` the expected update map.
private theorem integral_tdDirection_eq {P : Matrix S S ℝ} (hP : ∀ a, ∑ b, P a b = 1)
    {π : S → ℝ} {ν : Measure (S × ℝ × S)} [IsProbabilityMeasure ν]
    (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b) {rmax : ℝ}
    (hr : ∀ᵐ O ∂ν, |O.2.1| ≤ rmax) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, ‖φ s‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ O, tdDirection γ φ θ O ∂ν =
      ∫ O, tdDirection γ φ 0 O ∂ν - tdOp P γ φ π θ := by
  have hsplit : ∀ O, tdDirection γ φ θ O = tdDirection γ φ 0 O -
      (⟪φ O.1, θ⟫_ℝ - γ * ⟪φ O.2.2, θ⟫_ℝ) • φ O.1 := fun O ↦ by
    simp only [tdDirection, inner_zero_right, mul_zero, add_zero, sub_zero, ← sub_smul]
    congr 1
    ring
  have hint := (integrable_tdDirection hr hγ0 hγ1 hφ θ).1
  have hint0 := (integrable_tdDirection hr hγ0 hγ1 hφ 0).1
  have hint2 : Integrable (fun O : S × ℝ × S ↦ (⟪φ O.1, θ⟫_ℝ - γ * ⟪φ O.2.2, θ⟫_ℝ) • φ O.1) ν :=
    (hint0.sub hint).congr (ae_of_all _ fun O ↦ by
      simp only [Pi.sub_apply]
      rw [hsplit O]
      abel)
  simp_rw [hsplit]
  rw [integral_sub hint0 hint2,
    integral_comp_pair hν (fun a b ↦ (⟪φ a, θ⟫_ℝ - γ * ⟪φ b, θ⟫_ℝ) • φ a)]
  congr 1
  simp only [tdOp, tdDir, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [smul_smul, ← sum_smul]
  congr 1
  rw [inner_sub_left, real_inner_smul_left, sum_inner]
  simp only [real_inner_smul_left]
  calc ∑ b, π a * P a b * (⟪φ a, θ⟫_ℝ - γ * ⟪φ b, θ⟫_ℝ)
      = π a * ((∑ b, P a b) * ⟪φ a, θ⟫_ℝ - γ * ∑ b, P a b * ⟪φ b, θ⟫_ℝ) := by
        rw [sum_mul, mul_sum, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun b _ ↦ by ring
    _ = π a * (⟪φ a, θ⟫_ℝ - γ * ∑ b, P a b * ⟪φ b, θ⟫_ℝ) := by rw [hP a, one_mul]

/-- **The mean direction of linear TD(0) is a pseudo-gradient. Let $S$ be a finite set with
decidable equality and measurable singletons, $P$ a stochastic matrix on $S$, $\pi$ a vector on $S$
with nonnegative entries and $\pi P = \pi$, $0 \le \gamma < 1$, and $\phi : S \to \mathbb R^d$
features with $\lVert \phi(i) \rVert_2 \le 1$. Put
$\lVert x \rVert_\Sigma^2 = \sum_i \pi_i \langle \phi(i), x \rangle^2$ and let $\omega > 0$ with
$\lVert x \rVert_\Sigma^2 \ge \omega \lVert x \rVert_2^2$ for every $x$. Let the observation
$O = (i, r, j)$ have a law $\nu$ on $S \times \mathbb R \times S$ under which $(i, j) = (a, b)$ with
probability $\pi_a P_{ab}$ and $|r| \le r_{\max}$ almost surely, and let
$\bar h(\theta) = \mathbb E[h_\theta(O)]$ be the mean TD(0) direction. Then exactly one $\theta^*$
satisfies $\bar h(\theta^*) = 0$, and, with $\sigma^2 = \mathbb E \lVert h_{\theta^*}(O) \rVert_2^2$
and $e = \theta - \theta^*$, every $\theta \in \mathbb R^d$ satisfies
$\langle \theta^* - \theta, \bar h(\theta) \rangle \ge (1 - \gamma)\lVert e \rVert_\Sigma^2$ and
$\mathbb E \lVert h_\theta(O) \rVert_2^2 \le 2\sigma^2 + 8 \lVert e \rVert_\Sigma^2$.** Here
$\Sigma = \sum_i \pi_i \phi(i)\phi(i)^\top$, and $\omega$ can be its smallest eigenvalue when that
is positive. The law of the reward given $(i, j)$ is not used, and $\pi$ is only assumed to have
nonnegative entries; it sums to $1$ by the other hypotheses.

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, in substance. -/
theorem tdDirection_spec [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a) (hπP : π ᵥ* P = π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, ‖φ i‖ ≤ 1) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ∀ x, ω * ‖x‖ ^ 2 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2) {ν : Measure (S × ℝ × S)}
    [IsProbabilityMeasure ν] (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b)
    {rmax : ℝ} (hr : ∀ᵐ O ∂ν, |O.2.1| ≤ rmax) :
    (∃! θs, ∫ O, tdDirection γ φ θs O ∂ν = 0) ∧
    ∀ θs, ∫ O, tdDirection γ φ θs O ∂ν = 0 → ∀ θ,
      (1 - γ) * ∑ i, π i * ⟪φ i, θ - θs⟫_ℝ ^ 2 ≤ ⟪θs - θ, ∫ O, tdDirection γ φ θ O ∂ν⟫_ℝ ∧
      ∫ O, ‖tdDirection γ φ θ O‖ ^ 2 ∂ν ≤
        2 * ∫ O, ‖tdDirection γ φ θs O‖ ^ 2 ∂ν + 8 * ∑ i, π i * ⟪φ i, θ - θs⟫_ℝ ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ O, tdDirection γ φ 0 O ∂ν := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      A = (tdOp P γ φ π).toLinearMap := ⟨_, rfl⟩
  have hAx : ∀ x, A x = tdOp P γ φ π x := fun x ↦ by rw [hA]; rfl
  have hmean : ∀ θ, ∫ O, tdDirection γ φ θ O ∂ν = b - A θ := fun θ ↦ by
    rw [hb, hAx]
    exact integral_tdDirection_eq (sum_row_of_mem_rowStochastic hP) hν hr hγ0 hγ1.le hφ θ
  have hcoer : ∀ x, (1 - γ) * ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
    rw [hAx]
    exact sub_mul_le_inner_tdOp hP hπ0 hπP hγ0 φ x
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := hcoer x
    rw [hx, inner_zero_right] at h
    have h2 := hω x
    have h3 : ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2 ≤ 0 := by
      by_contra hc
      have : 0 < (1 - γ) * ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2 := mul_pos (by linarith) (lt_of_not_ge hc)
      linarith
    have h4 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])
  have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.1 hinj
  have hzero : ∀ θs, ∫ O, tdDirection γ φ θs O ∂ν = 0 ↔ A θs = b := fun θs ↦ by
    rw [hmean, sub_eq_zero, eq_comm]
  refine ⟨?_, fun θs hθs θ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨θs, hθs⟩ := hsurj b
    exact ⟨θs, (hzero θs).2 hθs, fun θ hθ ↦ hinj (((hzero θ).1 hθ).trans hθs.symm)⟩
  · -- the mean direction points towards `θ*`
    rw [hmean, ← (hzero θs).1 hθs, ← map_sub]
    have h := hcoer (θs - θ)
    have heq : ∀ i, ⟪φ i, θ - θs⟫_ℝ ^ 2 = ⟪φ i, θs - θ⟫_ℝ ^ 2 := fun i ↦ by
      rw [← neg_sub θs θ, inner_neg_right, neg_sq]
    simp_rw [heq]
    exact h
  · -- the second moment
    have hrow := sum_row_of_mem_rowStochastic hP
    have hstat : ∀ b, ∑ a, π a * P a b = π b := fun b ↦ by
      simpa [vecMul, dotProduct] using congrFun hπP b
    have hsplit : ∀ O, tdDirection γ φ θ O = tdDirection γ φ θs O +
        (γ * ⟪φ O.2.2, θ - θs⟫_ℝ - ⟪φ O.1, θ - θs⟫_ℝ) • φ O.1 := fun O ↦ by
      simp only [tdDirection, inner_sub_right, ← add_smul]
      congr 1
      ring
    have hpt : ∀ O, ‖tdDirection γ φ θ O‖ ^ 2 ≤ 2 * ‖tdDirection γ φ θs O‖ ^ 2 +
        4 * ⟪φ O.2.2, θ - θs⟫_ℝ ^ 2 + 4 * ⟪φ O.1, θ - θs⟫_ℝ ^ 2 := fun O ↦ by
      rw [hsplit O]
      obtain ⟨c, hc⟩ : ∃ c, c = γ * ⟪φ O.2.2, θ - θs⟫_ℝ - ⟪φ O.1, θ - θs⟫_ℝ := ⟨_, rfl⟩
      rw [← hc]
      have h1 := norm_add_le (tdDirection γ φ θs O) (c • φ O.1)
      have h2 : ‖c • φ O.1‖ ≤ |c| := by
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [hφ O.1, abs_nonneg c]
      have h3 : c ^ 2 ≤ 2 * ⟪φ O.2.2, θ - θs⟫_ℝ ^ 2 + 2 * ⟪φ O.1, θ - θs⟫_ℝ ^ 2 := by
        rw [hc]
        have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (γ * ⟪φ O.2.2, θ - θs⟫_ℝ + ⟪φ O.1, θ - θs⟫_ℝ),
          sq_nonneg ⟪φ O.2.2, θ - θs⟫_ℝ]
      have h4 : ‖c • φ O.1‖ ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs c]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h5 : ‖tdDirection γ φ θs O + c • φ O.1‖ ^ 2 ≤
          (‖tdDirection γ φ θs O‖ + ‖c • φ O.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h6 : (‖tdDirection γ φ θs O‖ + ‖c • φ O.1‖) ^ 2 ≤
          2 * ‖tdDirection γ φ θs O‖ ^ 2 + 2 * ‖c • φ O.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖tdDirection γ φ θs O‖ - ‖c • φ O.1‖)]
      linarith
    have hJ : ∫ O, ⟪φ O.2.2, θ - θs⟫_ℝ ^ 2 ∂ν = ∑ i, π i * ⟪φ i, θ - θs⟫_ℝ ^ 2 := by
      rw [integral_comp_pair hν (fun _ b ↦ ⟪φ b, θ - θs⟫_ℝ ^ 2), sum_comm]
      refine sum_congr rfl fun b _ ↦ ?_
      simp only [smul_eq_mul]
      rw [← sum_mul, hstat b]
    have hI : ∫ O, ⟪φ O.1, θ - θs⟫_ℝ ^ 2 ∂ν = ∑ i, π i * ⟪φ i, θ - θs⟫_ℝ ^ 2 := by
      rw [integral_comp_pair hν (fun a _ ↦ ⟪φ a, θ - θs⟫_ℝ ^ 2)]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [smul_eq_mul]
      rw [← sum_mul, ← mul_sum, hrow a, mul_one]
    have hiθ := (integrable_tdDirection hr hγ0 hγ1.le hφ θ).2
    have hiθs := (integrable_tdDirection hr hγ0 hγ1.le hφ θs).2
    have hiJ := integrable_comp_pair (ν := ν) (fun _ b ↦ ⟪φ b, θ - θs⟫_ℝ ^ 2)
    have hiI := integrable_comp_pair (ν := ν) (fun a _ ↦ ⟪φ a, θ - θs⟫_ℝ ^ 2)
    have hi1 : Integrable (fun O ↦ 2 * ‖tdDirection γ φ θs O‖ ^ 2) ν := hiθs.const_mul 2
    have hi2 : Integrable (fun O : S × ℝ × S ↦ 4 * ⟪φ O.2.2, θ - θs⟫_ℝ ^ 2) ν := hiJ.const_mul 4
    have hi3 : Integrable (fun O : S × ℝ × S ↦ 4 * ⟪φ O.1, θ - θs⟫_ℝ ^ 2) ν := hiI.const_mul 4
    have hi12 : Integrable (fun O ↦ 2 * ‖tdDirection γ φ θs O‖ ^ 2 +
        4 * ⟪φ O.2.2, θ - θs⟫_ℝ ^ 2) ν := hi1.add hi2
    calc ∫ O, ‖tdDirection γ φ θ O‖ ^ 2 ∂ν
        ≤ ∫ O, (2 * ‖tdDirection γ φ θs O‖ ^ 2 + 4 * ⟪φ O.2.2, θ - θs⟫_ℝ ^ 2 +
            4 * ⟪φ O.1, θ - θs⟫_ℝ ^ 2) ∂ν := integral_mono hiθ (hi12.add hi3) hpt
      _ = 2 * ∫ O, ‖tdDirection γ φ θs O‖ ^ 2 ∂ν + 8 * ∑ i, π i * ⟪φ i, θ - θs⟫_ℝ ^ 2 := by
          rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
            integral_const_mul, integral_const_mul, hJ, hI]
          ring

end Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient
