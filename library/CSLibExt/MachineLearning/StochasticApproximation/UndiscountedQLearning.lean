/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import CSLibExt.MachineLearning.StochasticApproximation.UndiscountedQLearningReduction
public import CSLibExt.MachineLearning.StochasticApproximation.Contraction

/-!
# Undiscounted Q-learning when every stationary policy is proper

In a stochastic shortest path problem with a cost-free absorbing state $\bar s$ and finite
nonempty sets $U(s)$ of available actions, when every stationary policy is proper, Q-learning with
sampled costs and next states converges almost surely to $Q^*$ at every pair.

* `ae_tendsto_optimalCostQ_of_forall_isProperPolicy`: the convergence.

## Proof

By `undiscountedQ_reduction`, the pairs at $\bar s$ stay at $0$ and on the other pairs the update
is the asynchronous iteration of the map $H$ of `undiscountedQMap` with centred noise. Its fixed
point is $Q^*$ (`undiscountedQMap_optimalCostQ`). With the weights $\xi$ and $\beta < 1$ of
`exists_weights_of_forall_isProperPolicy`, $H$ is a contraction toward $Q^*$ in the maximum norm
weighted by $\xi$ at the state of each pair, since the minima over the available actions move by
at most the largest difference. `ae_tendsto_of_contraction` concludes.

## References

* J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16
  (1994), Section 7, Theorem 4(b).
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.SampledNoise
open Cslib.MachineLearning.StochasticApproximation.Contraction
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

variable {S A : Type*} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}

/-- **Undiscounted Q-learning converges when every stationary policy is proper. Let $S$ be a finite
set of states with decidable equality, all of whose subsets are measurable, containing a state
$\bar s$; let each state $s$ have a finite nonempty set $U(s)$ of actions, and let $p(s, a, s')$ be
transition probabilities, nonnegative with $\sum_{s'} p(s, a, s') = 1$ at the pairs with
$a \in U(s)$. For each such pair let $\kappa_{s,a}$ be a probability measure on
$\mathbb R \times S$, the joint law of the cost and the next state, whose cost has a finite second
moment and mean $\bar c(s, a)$ and whose next state has law $p(s, a, \cdot)$. The state $\bar s$ is
absorbing and cost-free: $p(\bar s, a, \bar s) = 1$ and the cost under $\kappa_{\bar s, a}$ is $0$
almost surely, for every $a \in U(\bar s)$. Suppose that every stationary policy with available
actions is proper. On a probability space with a filtration $(\mathcal F_t)$, let $Q_0$, indexed by
the pairs $(s, a)$ with $a \in U(s)$, be $\mathcal F_0$-measurable with $Q_0(\bar s, a) = 0$; for
every time $t$ and pair $i$, let the step $\alpha_i(t)$ be $\mathcal F_t$-measurable and the sample
$(C_i(t), Y_i(t))$ be $\mathcal F_{t+1}$-measurable with law $\kappa_i$ and independent of
$\mathcal F_t$. Let $Q_{t+1}(i) = Q_t(i) + \alpha_i(t)(C_i(t) + m_t(Y_i(t)) - Q_t(i))$, where
$m_t(s') = \min_{a' \in U(s')} Q_t(s', a')$. If almost surely every step lies in $[0, 1]$,
$\sum_t \alpha_i(t) = \infty$ for every pair, and every partial sum of $\alpha_i(t)^2$ is at most a
deterministic constant, then the optimal cost to go $V^*$ is finite and almost surely $Q_t \to Q^*$,
at every pair, those at $\bar s$ included.**

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine
Learning 16 (1994), Section 7, Theorem 4(b), in substance. -/
theorem ae_tendsto_optimalCostQ_of_forall_isProperPolicy [MeasurableSpace S]
    [MeasurableSingletonClass S] (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ}
    {c : S → A → ℝ} (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) {κ : S → A → Measure (ℝ × S)}
    (hκ : ∀ s a, a ∈ U s → IsProbabilityMeasure (κ s a))
    (hκ2 : ∀ s a, a ∈ U s → Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ s a))
    (hκc : ∀ s a, a ∈ U s → ∫ z, z.1 ∂(κ s a) = c s a)
    (hκp : ∀ s a, a ∈ U s → ∀ s', (κ s a).real (univ ×ˢ {s'}) = p s a s')
    (habs : ∀ a ∈ U sbar, p sbar a sbar = 1) (hfree : ∀ a ∈ U sbar, ∀ᵐ z ∂(κ sbar a), z.1 = 0)
    (hall : ∀ π : S → A, (∀ s, π s ∈ U s) → IsProperPolicy p sbar π)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {Q : ℕ → Ω → {p : S × A // p.2 ∈ U p.1} → ℝ}
    {α C : {p : S × A // p.2 ∈ U p.1} → ℕ → Ω → ℝ} {Y : {p : S × A // p.2 ∈ U p.1} → ℕ → Ω → S}
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hQ0s : ∀ ω i, i.1.1 = sbar → Q 0 ω i = 0)
    (hα : ∀ i t, Measurable[ℱ t] (α i t))
    (hCY : ∀ i t, Measurable[ℱ (t + 1)] fun ω ↦ (C i t ω, Y i t ω))
    (hlaw : ∀ i t, μ.map (fun ω ↦ (C i t ω, Y i t ω)) = κ i.1.1 i.1.2)
    (hind : ∀ i t,
      Indep (ℱ t) (MeasurableSpace.comap (fun ω ↦ (C i t ω, Y i t ω)) inferInstance) μ)
    (hQ : ∀ t ω i, Q (t + 1) ω i =
      Q t ω i + α i t ω * (C i t ω + minAvailable U hU (Q t ω) (Y i t ω) - Q t ω i))
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    {K : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ K) :
    (∀ s, optimalCostToGo p c U s ≠ ⊤ ∧ optimalCostToGo p c U s ≠ ⊥) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Q t ω) atTop (𝓝 fun i ↦ optimalCostQ p c U i.1.1 i.1.2) := by
  have : Finite {p : S × A // p.2 ∈ U p.1} :=
    Finite.of_injective (fun x ↦ (⟨x.1.1, ⟨x.1.2, x.2⟩⟩ : Σ s, U s)) fun x y h ↦ by
      simp only [Sigma.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      ext
      · exact h1
      · exact (Subtype.heq_iff_coe_eq (by simp [h1])).1 h2
  have := Fintype.ofFinite {p : S × A // p.2 ∈ U p.1}
  have hc : ∀ a ∈ U sbar, c sbar a = 0 := fun a ha ↦ by
    have := hκ sbar a ha
    rw [← hκc sbar a ha]
    exact integral_eq_zero_of_ae (hfree a ha)
  obtain ⟨hfin, hQs, hFx, -⟩ := undiscountedQMap_optimalCostQ hU hp0 hp1 habs hc
    ⟨fun s ↦ (hU s).choose, fun s ↦ (hU s).choose_spec, hall _ fun s ↦ (hU s).choose_spec⟩
    (fun π hπ hnp ↦ absurd (hall π hπ) hnp)
  obtain ⟨hzero, hxm, w, Ae, hx, hw_meas, hwn⟩ := undiscountedQ_reduction hU hκ hκ2 hκc hκp habs
    hfree hQ0 hQ0s hα hCY hlaw hind hQ
  obtain ⟨ξ, β, hξ, hβ, hξβ⟩ := exists_weights_of_forall_isProperPolicy hp0 hp1 habs hU hall
  refine ⟨hfin, ?_⟩
  set g := minNonterminal sbar U hU with hg
  set F := undiscountedQMap sbar U hU p c with hFdef
  set xstar : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ :=
    fun j ↦ optimalCostQ p c U j.1.1.1 j.1.1.2 with hxstar
  set v : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ :=
    fun j ↦ ξ ⟨j.1.1.1, j.2⟩ with hvdef
  have hv : ∀ j, 0 < v j := fun j ↦ hξ _
  have hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ max β 0 * weightedMaxNorm v (y - xstar) := by
    intro y
    set r := weightedMaxNorm v (y - xstar)
    have hr0 : 0 ≤ r := weightedMaxNorm_nonneg hv _
    refine weightedMaxNorm_le hv (mul_nonneg (le_max_right _ _) hr0) fun j ↦ ?_
    have hpj : ∀ s', 0 ≤ p j.1.1.1 j.1.1.2 s' := fun s' ↦ hp0 _ _ s' j.1.2
    have hbound : ∀ s', |g y s' - g xstar s'| ≤ if h : s' = sbar then 0 else ξ ⟨s', h⟩ * r := by
      intro s'
      by_cases h : s' = sbar
      · simp [hg, minNonterminal, h]
      · simp only [hg, minNonterminal, h, ↓reduceDIte]
        refine abs_inf'_sub_inf'_le (hU s').attach fun a _ ↦ ?_
        have := abs_le_mul_weightedMaxNorm hv (y - xstar) ⟨⟨(s', a.1), a.2⟩, h⟩
        simpa [hvdef] using this
    have e : (F y - xstar) j = ∑ s', p j.1.1.1 j.1.1.2 s' * (g y s' - g xstar s') := by
      conv_lhs => rw [← hFx]
      simp only [Pi.sub_apply, hFdef, undiscountedQMap, mul_sub, Finset.sum_sub_distrib]
      ring
    have hsplit : ∑ s', p j.1.1.1 j.1.1.2 s' *
        (if h : s' = sbar then (0 : ℝ) else ξ ⟨s', h⟩ * r) =
        (∑ s' : {s // s ≠ sbar}, p j.1.1.1 j.1.1.2 s'.1 * ξ s') * r := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ sbar, Finset.sum_mul]
      simp only [↓reduceDIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [y.2, mul_assoc]
    calc |(F y - xstar) j| ≤ ∑ s', p j.1.1.1 j.1.1.2 s' * |g y s' - g xstar s'| := by
          rw [e]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hpj s')]
      _ ≤ ∑ s', p j.1.1.1 j.1.1.2 s' * (if h : s' = sbar then 0 else ξ ⟨s', h⟩ * r) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hbound s') (hpj s')
      _ = (∑ s' : {s // s ≠ sbar}, p j.1.1.1 j.1.1.2 s'.1 * ξ s') * r := hsplit
      _ ≤ (β * ξ ⟨j.1.1.1, j.2⟩) * r :=
          mul_le_mul_of_nonneg_right (hξβ ⟨j.1.1.1, j.2⟩ j.1.1.2 j.1.2) hr0
      _ ≤ v j * (max β 0 * r) := by
          have hξj := hξ ⟨j.1.1.1, j.2⟩
          have := le_max_left β 0
          simp only [hvdef]
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hξj.le hr0)]
  have hconv := ae_tendsto_of_contraction (μ := μ) (ℱ := ℱ) hx (fun _ _ _ _ ↦ le_rfl)
    (Eventually.of_forall fun _ _ _ ↦ tendsto_id) (hxm 0).stronglyMeasurable hw_meas
    (fun j t ↦ ((hα j.1 t).stronglyMeasurable)) (fun _ _ _ ↦ measurable_const)
    (measurable_undiscountedQMap hU p c) hwn
    (hα01.mono fun ω h j t ↦ h j.1 t) (hα_div.mono fun ω h j ↦ h j.1)
    (hα_sq.mono fun ω h j n ↦ h j.1 n) hv (le_max_right _ _) (max_lt hβ one_pos) hF
  filter_upwards [hconv, hzero] with ω hω hz
  exact tendsto_of_tendsto_nonterminal (hz · ) (fun i hi ↦ by
    have hm : i.1.2 ∈ U sbar := hi ▸ i.2
    rw [hi]
    exact hQs _ hm) hω

/-- **Undiscounted Q-learning converges when every stationary policy is proper, with the planned
hypotheses. Let $S$ be a finite set of states with decidable equality, all of whose subsets are
measurable, containing a state $\bar s$; let each state $s$ have a finite nonempty set $U(s)$ of
actions, and let $p(s, a, s')$ be transition probabilities, nonnegative with
$\sum_{s'} p(s, a, s') = 1$. For each pair $(s, a)$ with $a \in U(s)$ let $\kappa_{s,a}$ be a
probability measure on $\mathbb R \times S$, the joint law of the cost and the next state, whose
cost has a finite variance and mean $\bar c(s, a)$ and whose next state has law $p(s, a, \cdot)$.
The state $\bar s$ is absorbing and cost-free: $p(\bar s, a, \bar s) = 1$ and the cost under
$\kappa_{\bar s, a}$ is $0$ almost surely, for every $a \in U(\bar s)$. Suppose that every
stationary policy with available actions is proper. On a probability space with a filtration
$(\mathcal F_t)$, let $Q_0$, indexed by the pairs $(s, a)$ with $a \in U(s)$, be
$\mathcal F_0$-measurable with $Q_0(\bar s, a) = 0$; for every time $t$ and pair $i$, let the step
$\alpha_i(t) \in [0, 1]$ be $\mathcal F_t$-measurable and the sample $(C_i(t), Y_i(t))$ be
$\mathcal F_{t+1}$-measurable with law $\kappa_i$, the samples of time $t$ being independent of each
other and of $\mathcal F_t$. Let $Q_{t+1}(i) = Q_t(i) + \alpha_i(t)(C_i(t) + m_t(Y_i(t)) - Q_t(i))$,
where $m_t(s') = \min_{a' \in U(s')} Q_t(s', a')$. If almost surely $\sum_t \alpha_i(t) = \infty$
for every pair and every partial sum of $\alpha_i(t)^2$ is at most a deterministic constant, then
almost surely $Q_t \to Q^*$, at every pair, those at $\bar s$ included.**

Of the independence of the samples of one time, only the independence of each sample from
$\mathcal F_t$ is used.

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning
16 (1994), Section 7, Theorem 4(b), in substance. -/
theorem ae_tendsto_optimalCostQ_of_iIndep_samples [MeasurableSpace S]
    [MeasurableSingletonClass S] (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ}
    {c : S → A → ℝ} (hp0 : ∀ s a s', 0 ≤ p s a s') (hp1 : ∀ s a, ∑ s', p s a s' = 1)
    {κ : S → A → Measure (ℝ × S)} (hκ : ∀ s a, a ∈ U s → IsProbabilityMeasure (κ s a))
    (hκvar : ∀ s a, a ∈ U s → evariance (fun z : ℝ × S ↦ z.1) (κ s a) < ∞)
    (hκc : ∀ s a, a ∈ U s → ∫ z, z.1 ∂(κ s a) = c s a)
    (hκp : ∀ s a, a ∈ U s → ∀ s', (κ s a).real (univ ×ˢ {s'}) = p s a s')
    (habs : ∀ a ∈ U sbar, p sbar a sbar = 1) (hfree : ∀ a ∈ U sbar, ∀ᵐ z ∂(κ sbar a), z.1 = 0)
    (hall : ∀ π : S → A, (∀ s, π s ∈ U s) → IsProperPolicy p sbar π)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {Q : ℕ → Ω → {p : S × A // p.2 ∈ U p.1} → ℝ}
    {α C : {p : S × A // p.2 ∈ U p.1} → ℕ → Ω → ℝ}
    {Y : {p : S × A // p.2 ∈ U p.1} → ℕ → Ω → S}
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hQ0s : ∀ ω i, i.1.1 = sbar → Q 0 ω i = 0)
    (hα : ∀ i t, Measurable[ℱ t] (α i t)) (hα01 : ∀ i t ω, α i t ω ∈ Icc (0 : ℝ) 1)
    (hCY : ∀ i t, Measurable[ℱ (t + 1)] fun ω ↦ (C i t ω, Y i t ω))
    (hlaw : ∀ i t, μ.map (fun ω ↦ (C i t ω, Y i t ω)) = κ i.1.1 i.1.2)
    (hind : ∀ t, iIndep (fun j : Option {p : S × A // p.2 ∈ U p.1} ↦ j.elim (ℱ t)
      fun i ↦ MeasurableSpace.comap (fun ω ↦ (C i t ω, Y i t ω)) inferInstance) μ)
    (hQ : ∀ t ω i, Q (t + 1) ω i =
      Q t ω i + α i t ω * (C i t ω + minAvailable U hU (Q t ω) (Y i t ω) - Q t ω i))
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    {K : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Q t ω) atTop (𝓝 fun i ↦ optimalCostQ p c U i.1.1 i.1.2) :=
  (ae_tendsto_optimalCostQ_of_forall_isProperPolicy hU (fun s a s' _ ↦ hp0 s a s')
    (fun s a _ ↦ hp1 s a) hκ
    (fun s a ha ↦ by
      have := hκ s a ha
      exact ((evariance_lt_top_iff_memLp measurable_fst.aestronglyMeasurable).1
        (hκvar s a ha)).integrable_sq) hκc hκp habs hfree hall
    hQ0 hQ0s hα hCY hlaw
    (fun i t ↦ (hind t).indep (i := none) (j := some i) (Option.some_ne_none i).symm) hQ
    (ae_of_all _ fun ω i t ↦ hα01 i t ω) hα_div hα_sq).2

end Cslib.MachineLearning.StochasticApproximation.QLearning
