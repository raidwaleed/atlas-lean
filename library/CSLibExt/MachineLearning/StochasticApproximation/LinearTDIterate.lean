/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.LinearTDPseudoGradient
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

/-!
# One step of linear TD(0) with independent observations

Linear TD(0) with step sizes $\alpha_t$ updates
$\theta_{t+1} = \theta_t + \alpha_t h_{\theta_t}(O_t)$ along the TD(0) direction $h_\theta$ of the
observations $O_0, O_1, \dots$. When the observations are independent and stationary, $\theta_t$
depends only on $O_0, \dots, O_{t-1}$, so it is independent of $O_t$, and the pseudo-gradient
property of the mean direction gives, for $0 \le \alpha_t \le (1 - \gamma)/8$ and
$e_t = \theta_t - \theta^*$,
$$\mathbb E \lVert e_{t+1} \rVert_2^2 \le \mathbb E \lVert e_t \rVert_2^2
  - \alpha_t (1 - \gamma) \mathbb E \lVert e_t \rVert_\Sigma^2 + 2 \alpha_t^2 \sigma^2.$$

* `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.tdIterate`: the iterates.
* `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.measurable_tdIterate`,
  `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.exists_bound_tdIterate` and
  `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.integrable_tdIterate`: the
  iterates are measurable and bounded almost surely, and their squared errors are integrable.
* `Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime.integral_tdIterate_succ_le`:
  the one-step inequality.

The direction, its zero $\theta^*$ and the two bounds on its mean come from
`CSLibExt.MachineLearning.StochasticApproximation.LinearTDPseudoGradient`.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.StochasticApproximation.LinearTDPseudoGradient
open scoped InnerProductSpace

namespace Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime

variable {S : Type*} {d : ℕ} {Ω : Type*}

/-- **TD(0) iterates. For a set $S$, a discount $\gamma \in \mathbb R$, features
$\phi : S \to \mathbb R^d$, step sizes $\alpha_0, \alpha_1, \dots \in \mathbb R$, a start
$\theta_0 \in \mathbb R^d$ and observations $O_0, O_1, \dots$ with values in
$S \times \mathbb R \times S$, the TD(0) iterates are $\theta_0$ and
$\theta_{t+1} = \theta_t + \alpha_t h_{\theta_t}(O_t)$, with $h_\theta$ the TD(0) direction.**

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, §3; introduced here, as notation. -/
noncomputable def tdIterate (γ : ℝ) (φ : S → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ0 : EuclideanSpace ℝ (Fin d)) (O : ℕ → Ω → S × ℝ × S) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ θ0
  | t + 1 => fun ω ↦ tdIterate γ φ α θ0 O t ω +
      α t • tdDirection γ φ (tdIterate γ φ α θ0 O t ω) (O t ω)

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]

-- The TD(0) direction is jointly measurable in the parameter and the observation.
private theorem measurable_tdDirection_prod (γ : ℝ) (φ : S → EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (S × ℝ × S) ↦ tdDirection γ φ p.1 p.2 := by
  have hin : Measurable fun q : EuclideanSpace ℝ (Fin d) × S ↦ ⟪φ q.2, q.1⟫_ℝ :=
    measurable_from_prod_countable_left fun s ↦
      ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ φ s).inner
        continuous_id).measurable
  have hj : Measurable fun p : EuclideanSpace ℝ (Fin d) × (S × ℝ × S) ↦ ⟪φ p.2.2.2, p.1⟫_ℝ :=
    hin.comp (measurable_fst.prodMk measurable_snd.snd.snd)
  have hi : Measurable fun p : EuclideanSpace ℝ (Fin d) × (S × ℝ × S) ↦ ⟪φ p.2.1, p.1⟫_ℝ :=
    hin.comp (measurable_fst.prodMk measurable_snd.fst)
  exact ((measurable_snd.snd.fst.add (measurable_const.mul hj)).sub hi).smul
    ((measurable_of_countable φ).comp measurable_snd.fst)

/-- **For a countable set $S$ with its discrete measurable structure, a measurable structure $m$ on
$\Omega$, $\gamma$, $\phi$, step sizes $\alpha$, a start $\theta_0$, observations
$O_r : \Omega \to S \times \mathbb R \times S$ and an integer $t \ge 0$ such that $O_r$ is
$m$-measurable for every $r < t$, the TD(0) iterate $\theta_t$ is $m$-measurable.**

Source: derived here. -/
theorem measurable_tdIterate {m : MeasurableSpace Ω} (γ : ℝ) (φ : S → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ0 : EuclideanSpace ℝ (Fin d)) {O : ℕ → Ω → S × ℝ × S} (t : ℕ)
    (hO : ∀ r < t, Measurable[m] (O r)) : Measurable[m] (tdIterate γ φ α θ0 O t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hθ := ih fun r hr ↦ hO r (by omega)
    exact hθ.add (((measurable_tdDirection_prod γ φ).comp
      (hθ.prodMk (hO t (by omega)))).const_smul (α t))

omit [MeasurableSingletonClass S] [Countable S] in
/-- **For a set $S$ with a measurable structure, a probability measure $\mu$ on $\Omega$, measurable
observations $O_0, O_1, \dots : \Omega \to S \times \mathbb R \times S$ each with law $\nu$, a
reward bounded by $r_{\max}$ in absolute value $\nu$-almost surely, $0 \le \gamma \le 1$, features
with $\lVert \phi(s) \rVert_2 \le 1$, step sizes $\alpha$, a start $\theta_0$ and an integer
$t \ge 0$, there is a constant $C$ with $\lVert \theta_t \rVert_2 \le C$ $\mu$-almost surely.**

Source: derived here. -/
theorem exists_bound_tdIterate [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure (S × ℝ × S)}
    {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t)) (hlaw : ∀ t, μ.map (O t) = ν)
    {rmax : ℝ} (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, ‖φ s‖ ≤ 1) (α : ℕ → ℝ)
    (θ0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ C, ∀ᵐ ω ∂μ, ‖tdIterate γ φ α θ0 O t ω‖ ≤ C := by
  induction t with
  | zero => exact ⟨‖θ0‖, ae_of_all _ fun ω ↦ le_rfl⟩
  | succ t ih =>
    obtain ⟨C, hC⟩ := ih
    have hrt : ∀ᵐ ω ∂μ, |(O t ω).2.1| ≤ rmax :=
      ae_of_ae_map (hOm t).aemeasurable (by rw [hlaw t]; exact hr)
    refine ⟨C + |α t| * (rmax + 2 * C), ?_⟩
    filter_upwards [hC, hrt] with ω hω hωr
    have hd := norm_tdDirection_le hγ0 hγ1 hφ (tdIterate γ φ α θ0 O t ω) (O t ω)
    calc ‖tdIterate γ φ α θ0 O (t + 1) ω‖
        ≤ ‖tdIterate γ φ α θ0 O t ω‖ +
            |α t| * ‖tdDirection γ φ (tdIterate γ φ α θ0 O t ω) (O t ω)‖ := by
          rw [tdIterate]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C + |α t| * (rmax + 2 * C) := by
          gcongr
          linarith

/-- **With the hypotheses of the almost sure bound, measurable observations, a finite set $S$, a
vector $\pi$ on $S$ with nonnegative entries and $y \in \mathbb R^d$, the functions
$\lVert \theta_t - y \rVert_2^2$ and $\sum_i \pi_i \langle \phi(i), \theta_t - y \rangle^2$ are
integrable for a probability measure.**

Source: derived here. -/
theorem integrable_tdIterate [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure (S × ℝ × S)} {O : ℕ → Ω → S × ℝ × S}
    (hOm : ∀ t, Measurable (O t)) (hlaw : ∀ t, μ.map (O t) = ν) {rmax : ℝ}
    (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, ‖φ s‖ ≤ 1) (α : ℕ → ℝ)
    (θ0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ ‖tdIterate γ φ α θ0 O t w - y‖ ^ 2) μ ∧
    Integrable (fun w ↦ ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - y⟫_ℝ ^ 2) μ := by
  have hθm : Measurable (tdIterate γ φ α θ0 O t) :=
    measurable_tdIterate γ φ α θ0 t fun r _ ↦ hOm r
  obtain ⟨C, hC⟩ := exists_bound_tdIterate hOm hlaw hr hγ0 hγ1 hφ α θ0 t
  have hle : ∀ᵐ w ∂μ, ‖tdIterate γ φ α θ0 O t w - y‖ ≤ C + ‖y‖ := by
    filter_upwards [hC] with w hw
    exact (norm_sub_le _ _).trans (by linarith)
  constructor
  · refine Integrable.of_bound ((hθm.sub_const y).norm.pow_const 2).aestronglyMeasurable
      ((C + ‖y‖) ^ 2) ?_
    filter_upwards [hle] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  · have hqm : Measurable fun w ↦ ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t w - y⟫_ℝ ^ 2 :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        (((continuous_const.inner continuous_id).measurable.comp (hθm.sub_const y)).pow_const 2)
    refine Integrable.of_bound hqm.aestronglyMeasurable (∑ i, π i * (C + ‖y‖) ^ 2) ?_
    filter_upwards [hle] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (hπ0 i) (sq_nonneg _))]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ0 i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hφ i)).trans hw)) 2

-- The iterate `θ_t` is independent of the observation `O_t`.
private theorem indepFun_tdIterate [MeasurableSpace Ω] {μ : Measure Ω}
    {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ) (γ : ℝ)
    (φ : S → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (θ0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    IndepFun (tdIterate γ φ α θ0 O t) (O t) μ := by
  have hST : Disjoint (range t) {t} := by simp
  have hWV := hind.indepFun_finset (range t) {t} hST fun r ↦ hOm r
  set W : Ω → (range t → S × ℝ × S) := fun ω r ↦ O r ω with hW
  set V : Ω → (({t} : Finset ℕ) → S × ℝ × S) := fun ω r ↦ O r ω with hV
  have hθ : Measurable[MeasurableSpace.comap W inferInstance] (tdIterate γ φ α θ0 O t) :=
    measurable_tdIterate (m := MeasurableSpace.comap W inferInstance) γ φ α θ0 t fun r hr ↦
      (measurable_pi_apply (⟨r, mem_range.2 hr⟩ : range t)).comp (comap_measurable W)
  have hOt : Measurable[MeasurableSpace.comap V inferInstance] (O t) :=
    (measurable_pi_apply (⟨t, mem_singleton_self t⟩ : ({t} : Finset ℕ))).comp
      (comap_measurable V)
  rw [IndepFun_iff_Indep] at hWV ⊢
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hWV hθ.comap_le) hOt.comap_le

-- The mean of a bounded function of `θ_t` and `O_t` integrates over `O_t` first.
private theorem integral_comp_tdIterate [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure (S × ℝ × S)} [IsProbabilityMeasure ν]
    {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    (hlaw : ∀ t, μ.map (O t) = ν) {rmax : ℝ} (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (α : ℕ → ℝ) (θ0 : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    {F : EuclideanSpace ℝ (Fin d) → S × ℝ × S → ℝ} (hF : Measurable (Function.uncurry F))
    (hFb : ∀ C, ∃ K, ∀ x o, ‖x‖ ≤ C → |o.2.1| ≤ rmax → |F x o| ≤ K) :
    Integrable (fun ω ↦ F (tdIterate γ φ α θ0 O t ω) (O t ω)) μ ∧
    Integrable (fun ω ↦ ∫ o, F (tdIterate γ φ α θ0 O t ω) o ∂ν) μ ∧
    ∫ ω, F (tdIterate γ φ α θ0 O t ω) (O t ω) ∂μ =
      ∫ ω, ∫ o, F (tdIterate γ φ α θ0 O t ω) o ∂ν ∂μ := by
  obtain ⟨C, hC⟩ := exists_bound_tdIterate hOm hlaw hr hγ0 hγ1 hφ α θ0 t
  obtain ⟨K, hK⟩ := hFb C
  have hθm : Measurable (tdIterate γ φ α θ0 O t) :=
    measurable_tdIterate γ φ α θ0 t fun r _ ↦ hOm r
  have hrt : ∀ᵐ ω ∂μ, |(O t ω).2.1| ≤ rmax :=
    ae_of_ae_map (hOm t).aemeasurable (by rw [hlaw t]; exact hr)
  have hFθ : Integrable (fun ω ↦ F (tdIterate γ φ α θ0 O t ω) (O t ω)) μ :=
    Integrable.of_bound (hF.comp (hθm.prodMk (hOm t))).aestronglyMeasurable K (by
      filter_upwards [hC, hrt] with ω h1 h2
      rw [Real.norm_eq_abs]
      exact hK _ _ h1 h2)
  have hprod : μ.map (fun ω ↦ (tdIterate γ φ α θ0 O t ω, O t ω)) =
      (μ.map (tdIterate γ φ α θ0 O t)).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hθm.aemeasurable (hOm t).aemeasurable).1
      (indepFun_tdIterate hOm hind γ φ α θ0 t), hlaw t]
  have hint : Integrable (Function.uncurry F) ((μ.map (tdIterate γ φ α θ0 O t)).prod ν) := by
    rw [← hprod, integrable_map_measure hF.aestronglyMeasurable
      (hθm.prodMk (hOm t)).aemeasurable]
    exact hFθ
  have hg : Measurable fun x ↦ ∫ o, F x o ∂ν :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hgθ : Integrable (fun ω ↦ ∫ o, F (tdIterate γ φ α θ0 O t ω) o ∂ν) μ :=
    (integrable_map_measure (g := fun x ↦ ∫ o, F x o ∂ν) hg.aestronglyMeasurable
      hθm.aemeasurable).1 hint.integral_prod_left
  refine ⟨hFθ, hgθ, ?_⟩
  calc ∫ ω, F (tdIterate γ φ α θ0 O t ω) (O t ω) ∂μ
      = ∫ p, Function.uncurry F p ∂((μ.map (tdIterate γ φ α θ0 O t)).prod ν) := by
        rw [← hprod, integral_map (hθm.prodMk (hOm t)).aemeasurable hF.aestronglyMeasurable]
        rfl
    _ = ∫ x, ∫ o, F x o ∂ν ∂(μ.map (tdIterate γ φ α θ0 O t)) := integral_prod _ hint
    _ = ∫ ω, ∫ o, F (tdIterate γ φ α θ0 O t ω) o ∂ν ∂μ :=
        integral_map hθm.aemeasurable hg.aestronglyMeasurable

/-- **One step of linear TD(0) with independent observations. Let $S$ be a finite set with decidable
equality and measurable singletons, $P$ a stochastic matrix on $S$, $\pi$ a vector on $S$ with
nonnegative entries and $\pi P = \pi$, $0 \le \gamma < 1$, features $\phi : S \to \mathbb R^d$ with
$\lVert \phi(i) \rVert_2 \le 1$,
$\lVert x \rVert_\Sigma^2 = \sum_i \pi_i \langle \phi(i), x \rangle^2$ and $\omega > 0$ with
$\lVert x \rVert_\Sigma^2 \ge \omega \lVert x \rVert_2^2$ for all $x$. Let $\nu$ be a law on
$S \times \mathbb R \times S$ under which $(i, j) = (a, b)$ with probability $\pi_a P_{ab}$ and
$|r| \le r_{\max}$ almost surely, let $\theta^*$ be the zero of the mean TD(0) direction under $\nu$
and $\sigma^2 = \mathbb E \lVert h_{\theta^*}(O) \rVert_2^2$. Let $O_0, O_1, \dots$ be independent
measurable observations, each with law $\nu$, under a probability measure, let $\theta_t$ be the
TD(0) iterates with step sizes $\alpha_t$, and let $t \ge 0$ with
$0 \le \alpha_t \le (1 - \gamma)/8$. Then, with $e_t = \theta_t - \theta^*$,
$$\mathbb E \lVert e_{t+1} \rVert_2^2 \le \mathbb E \lVert e_t \rVert_2^2 -
\alpha_t (1 - \gamma) \mathbb E \lVert e_t \rVert_\Sigma^2 + 2 \alpha_t^2 \sigma^2$$.**

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, in substance. -/
theorem integral_tdIterate_succ_le [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ} (hπ0 : ∀ a, 0 ≤ π a) (hπP : π ᵥ* P = π) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, ‖φ i‖ ≤ 1)
    {ω : ℝ} (hω0 : 0 < ω) (hω : ∀ x, ω * ‖x‖ ^ 2 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2)
    {ν : Measure (S × ℝ × S)} [IsProbabilityMeasure ν]
    (hν : ∀ a b, ν.real {p | p.1 = a ∧ p.2.2 = b} = π a * P a b) {rmax : ℝ}
    (hr : ∀ᵐ o ∂ν, |o.2.1| ≤ rmax) {θs : EuclideanSpace ℝ (Fin d)}
    (hθs : ∫ o, tdDirection γ φ θs o ∂ν = 0) [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {O : ℕ → Ω → S × ℝ × S} (hOm : ∀ t, Measurable (O t))
    (hind : iIndepFun O μ) (hlaw : ∀ t, μ.map (O t) = ν) (α : ℕ → ℝ)
    (θ0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (hα0 : 0 ≤ α t) (hα1 : α t ≤ (1 - γ) / 8) :
    ∫ ω, ‖tdIterate γ φ α θ0 O (t + 1) ω - θs‖ ^ 2 ∂μ ≤
      ∫ ω, ‖tdIterate γ φ α θ0 O t ω - θs‖ ^ 2 ∂μ -
        α t * (1 - γ) * ∫ ω, ∑ i, π i * ⟪φ i, tdIterate γ φ α θ0 O t ω - θs⟫_ℝ ^ 2 ∂μ +
        2 * α t ^ 2 * ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν := by
  have hspec := (tdDirection_spec hP hπ0 hπP hγ0 hγ1 hφ hω0 hω hν hr).2 θs hθs
  obtain ⟨θt, hθt⟩ : ∃ θt, θt = tdIterate γ φ α θ0 O t := ⟨_, rfl⟩
  have hnext : ∀ w, tdIterate γ φ α θ0 O (t + 1) w - θs =
      (θt w - θs) + α t • tdDirection γ φ (θt w) (O t w) := fun w ↦ by
    rw [hθt, tdIterate]
    exact add_sub_right_comm _ _ _
  simp_rw [hnext, ← hθt]
  have hθm : Measurable θt := hθt ▸ measurable_tdIterate γ φ α θ0 t fun r _ ↦ hOm r
  obtain ⟨C, hC⟩ := exists_bound_tdIterate hOm hlaw hr hγ0 hγ1.le hφ α θ0 t
  rw [← hθt] at hC
  -- the three pieces
  set σ2 := ∫ o, ‖tdDirection γ φ θs o‖ ^ 2 ∂ν with hσ2
  have hq : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ ∑ i, π i * ⟪φ i, x⟫_ℝ ^ 2 := fun x ↦
    sum_nonneg fun i _ ↦ mul_nonneg (hπ0 i) (sq_nonneg _)
  have hF1m : Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (o : S × ℝ × S) ↦
      ⟪x - θs, tdDirection γ φ x o⟫_ℝ) :=
    Measurable.inner (measurable_fst.sub_const θs) (measurable_tdDirection_prod γ φ)
  have hF2m : Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (o : S × ℝ × S) ↦
      ‖tdDirection γ φ x o‖ ^ 2) := (measurable_tdDirection_prod γ φ).norm.pow_const 2
  have hF1 := integral_comp_tdIterate hOm hind hlaw hr hγ0 hγ1.le hφ α θ0 t hF1m (fun C ↦
    ⟨(C + ‖θs‖) * (rmax + 2 * C), fun x o hx ho ↦ by
      have hd := norm_tdDirection_le hγ0 hγ1.le hφ x o
      have hC0 : 0 ≤ C := (norm_nonneg x).trans hx
      calc |⟪x - θs, tdDirection γ φ x o⟫_ℝ| ≤ ‖x - θs‖ * ‖tdDirection γ φ x o‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (C + ‖θs‖) * (rmax + 2 * C) :=
            mul_le_mul ((norm_sub_le _ _).trans (by linarith)) (by linarith) (norm_nonneg _)
              (by positivity)⟩)
  have hF2 := integral_comp_tdIterate hOm hind hlaw hr hγ0 hγ1.le hφ α θ0 t hF2m (fun C ↦
    ⟨(rmax + 2 * C) ^ 2, fun x o hx ho ↦ by
      have hd := norm_tdDirection_le hγ0 hγ1.le hφ x o
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2⟩)
  rw [← hθt] at hF1 hF2
  -- integrability of the squared errors
  have he0 := (integrable_tdIterate hOm hlaw hr hγ0 hγ1.le hφ α θ0 t hπ0 θs).1
  have hqi := (integrable_tdIterate hOm hlaw hr hγ0 hγ1.le hφ α θ0 t hπ0 θs).2
  rw [← hθt] at he0 hqi
  -- the mean of the cross term and of the squared direction
  have hG1 : ∀ x : EuclideanSpace ℝ (Fin d), ∫ o, ⟪x - θs, tdDirection γ φ x o⟫_ℝ ∂ν ≤
      -((1 - γ) * ∑ i, π i * ⟪φ i, x - θs⟫_ℝ ^ 2) := fun x ↦ by
    rw [integral_inner (integrable_tdDirection hr hγ0 hγ1.le hφ x).1]
    have h := (hspec x).1
    have hneg : ⟪x - θs, ∫ o, tdDirection γ φ x o ∂ν⟫_ℝ =
        -⟪θs - x, ∫ o, tdDirection γ φ x o ∂ν⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  have hG2 : ∀ x : EuclideanSpace ℝ (Fin d), ∫ o, ‖tdDirection γ φ x o‖ ^ 2 ∂ν ≤
      2 * σ2 + 8 * ∑ i, π i * ⟪φ i, x - θs⟫_ℝ ^ 2 := fun x ↦ (hspec x).2
  have hI1 : ∫ w, ⟪θt w - θs, tdDirection γ φ (θt w) (O t w)⟫_ℝ ∂μ ≤
      -((1 - γ) * ∫ w, ∑ i, π i * ⟪φ i, θt w - θs⟫_ℝ ^ 2 ∂μ) := by
    rw [hF1.2.2, ← integral_const_mul, ← integral_neg]
    exact integral_mono hF1.2.1 (hqi.const_mul _).neg fun w ↦ hG1 (θt w)
  have hI2 : ∫ w, ‖tdDirection γ φ (θt w) (O t w)‖ ^ 2 ∂μ ≤
      2 * σ2 + 8 * ∫ w, ∑ i, π i * ⟪φ i, θt w - θs⟫_ℝ ^ 2 ∂μ := by
    rw [hF2.2.2]
    calc ∫ w, ∫ o, ‖tdDirection γ φ (θt w) o‖ ^ 2 ∂ν ∂μ
        ≤ ∫ w, (2 * σ2 + 8 * ∑ i, π i * ⟪φ i, θt w - θs⟫_ℝ ^ 2) ∂μ :=
          integral_mono hF2.2.1 ((integrable_const _).add (hqi.const_mul 8)) fun w ↦ hG2 (θt w)
      _ = 2 * σ2 + 8 * ∫ w, ∑ i, π i * ⟪φ i, θt w - θs⟫_ℝ ^ 2 ∂μ := by
          rw [integral_add (integrable_const _) (hqi.const_mul 8), integral_const, probReal_univ,
            one_smul, integral_const_mul]
  -- expanding the square
  have hexp : ∀ w, ‖(θt w - θs) + α t • tdDirection γ φ (θt w) (O t w)‖ ^ 2 =
      ‖θt w - θs‖ ^ 2 + 2 * α t * ⟪θt w - θs, tdDirection γ φ (θt w) (O t w)⟫_ℝ +
        α t ^ 2 * ‖tdDirection γ φ (θt w) (O t w)‖ ^ 2 := fun w ↦ by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hexp]
  have hA1 : Integrable (fun w ↦ 2 * α t * ⟪θt w - θs, tdDirection γ φ (θt w) (O t w)⟫_ℝ) μ :=
    hF1.1.const_mul _
  have hA2 : Integrable (fun w ↦ α t ^ 2 * ‖tdDirection γ φ (θt w) (O t w)‖ ^ 2) μ :=
    hF2.1.const_mul _
  have hA01 : Integrable (fun w ↦ ‖θt w - θs‖ ^ 2 +
      2 * α t * ⟪θt w - θs, tdDirection γ φ (θt w) (O t w)⟫_ℝ) μ := he0.add hA1
  rw [integral_add hA01 hA2, integral_add he0 hA1, integral_const_mul, integral_const_mul]
  have hQ0 : 0 ≤ ∫ w, ∑ i, π i * ⟪φ i, θt w - θs⟫_ℝ ^ 2 ∂μ :=
    integral_nonneg fun w ↦ hq _
  have hα8 : 8 * α t ^ 2 ≤ α t * (1 - γ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hI1 (by positivity : (0 : ℝ) ≤ 2 * α t),
    mul_le_mul_of_nonneg_left hI2 (sq_nonneg (α t))]

end Cslib.MachineLearning.StochasticApproximation.LinearTDFiniteTime
