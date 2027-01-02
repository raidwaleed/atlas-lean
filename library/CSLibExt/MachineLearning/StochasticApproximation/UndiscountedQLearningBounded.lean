/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import CSLibExt.MachineLearning.StochasticApproximation.UndiscountedQLearningReduction
public import CSLibExt.MachineLearning.StochasticApproximation.MonotoneMap

/-!
# Undiscounted Q-learning when its iterates stay bounded

In a stochastic shortest path problem with a cost-free absorbing state $\bar s$ and finite
nonempty sets $U(s)$ of available actions, suppose that some stationary policy is proper and that
every improper policy has an infinite cost to go from some state. Then Q-learning with sampled
costs and next states, whose iterates stay bounded almost surely, converges almost surely to $Q^*$
at every pair.

* `ae_tendsto_optimalCostQ_of_bounded`: the convergence.

## Proof

By `undiscountedQ_reduction`, the pairs at $\bar s$ stay at $0$ and on the other pairs the update
is the asynchronous iteration of the map $H$ of `undiscountedQMap` with centred noise; its only
fixed point is $Q^*$ (`undiscountedQMap_optimalCostQ`). The map $H$ is monotone and continuous,
and since the transition probabilities among the states $s \ne \bar s$ sum to at most $1$,
$H(y) - r \le H(y - r) \le H(y + r) \le H(y) + r$ for $r > 0$. `ae_tendsto_of_monotone` concludes.

## References

* J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16
  (1994), Section 7, Assumption 7 and Theorem 4(c).
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.SampledNoise
open Cslib.MachineLearning.StochasticApproximation.MonotoneMap
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

variable {S A : Type*} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}

/-- **Undiscounted Q-learning converges when its iterates stay bounded. Let $S$ be a finite set
of states with decidable equality, all of whose subsets are measurable, containing a state
$\bar s$; let each state $s$ have a finite nonempty set $U(s)$ of actions, and let $p(s, a, s')$ be
transition probabilities, nonnegative with $\sum_{s'} p(s, a, s') = 1$ at the pairs with
$a \in U(s)$. For each such pair let $\kappa_{s,a}$ be a probability measure on
$\mathbb R \times S$, the joint law of the cost and the next state, whose cost has a finite second
moment and mean $\bar c(s, a)$ and whose next state has law $p(s, a, \cdot)$. The state $\bar s$ is
absorbing and cost-free: $p(\bar s, a, \bar s) = 1$ and the cost under $\kappa_{\bar s, a}$ is $0$
almost surely, for every $a \in U(\bar s)$. Suppose that some stationary policy with available
actions is proper and that every such policy which is not proper has $V^\pi(s) = +\infty$ for at
least one state $s$. On a probability space with a filtration $(\mathcal F_t)$, let $Q_0$, indexed
by the pairs $(s, a)$ with $a \in U(s)$, be $\mathcal F_0$-measurable with $Q_0(\bar s, a) = 0$;
for every time $t$ and pair $i$, let the step $\alpha_i(t)$ be $\mathcal F_t$-measurable and the
sample $(C_i(t), Y_i(t))$ be $\mathcal F_{t+1}$-measurable with law $\kappa_i$ and independent of
$\mathcal F_t$. Let $Q_{t+1}(i) = Q_t(i) + \alpha_i(t)(C_i(t) + m_t(Y_i(t)) - Q_t(i))$, where
$m_t(s') = \min_{a' \in U(s')} Q_t(s', a')$. If almost surely every step lies in $[0, 1]$,
$\sum_t \alpha_i(t) = \infty$ for every pair, every partial sum of $\alpha_i(t)^2$ is at most a
deterministic constant, and the sequence $(Q_t)$ is bounded, then the optimal cost to go $V^*$ is
finite and almost surely $Q_t \to Q^*$, at every pair, those at $\bar s$ included.**

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine
Learning 16 (1994), Section 7, Theorem 4(c), in substance. -/
theorem ae_tendsto_optimalCostQ_of_bounded [MeasurableSpace S]
    [MeasurableSingletonClass S] (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ}
    {c : S → A → ℝ} (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) {κ : S → A → Measure (ℝ × S)}
    (hκ : ∀ s a, a ∈ U s → IsProbabilityMeasure (κ s a))
    (hκ2 : ∀ s a, a ∈ U s → Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ s a))
    (hκc : ∀ s a, a ∈ U s → ∫ z, z.1 ∂(κ s a) = c s a)
    (hκp : ∀ s a, a ∈ U s → ∀ s', (κ s a).real (univ ×ˢ {s'}) = p s a s')
    (habs : ∀ a ∈ U sbar, p sbar a sbar = 1) (hfree : ∀ a ∈ U sbar, ∀ᵐ z ∂(κ sbar a), z.1 = 0)
    (hsome : ∃ π : S → A, (∀ s, π s ∈ U s) ∧ IsProperPolicy p sbar π)
    (himp : ∀ π : S → A, (∀ s, π s ∈ U s) → ¬ IsProperPolicy p sbar π →
      ∃ s, costToGo p c π s = ⊤)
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
    {K : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ K)
    (hbdd : ∀ᵐ ω ∂μ, ∃ B, ∀ t i, |Q t ω i| ≤ B) :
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
  obtain ⟨hfin, hQs, hFx, huniq⟩ := undiscountedQMap_optimalCostQ hU hp0 hp1 habs hc hsome himp
  obtain ⟨hzero, hxm, w, Ae, hx, hw_meas, hwn⟩ := undiscountedQ_reduction hU hκ hκ2 hκc hκp habs
    hfree hQ0 hQ0s hα hCY hlaw hind hQ
  refine ⟨hfin, ?_⟩
  set F := undiscountedQMap sbar U hU p c with hFdef
  -- the summary is monotone and moves with constant shifts
  have hm_mono : ∀ {y y' : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ}, y ≤ y' →
      ∀ s', minNonterminal sbar U hU y s' ≤ minNonterminal sbar U hU y' s' := by
    intro y y' h s'
    unfold minNonterminal
    split_ifs with hs
    · exact le_rfl
    · exact Finset.le_inf' _ _ fun a ha ↦ (Finset.inf'_le _ ha).trans (h _)
  have hm_shift : ∀ (y : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ) (r : ℝ) (s' : S),
      minNonterminal sbar U hU (fun i ↦ y i + r) s' =
        minNonterminal sbar U hU y s' + if s' = sbar then 0 else r := by
    intro y r s'
    unfold minNonterminal
    split_ifs with hs
    · simp
    · apply le_antisymm
      · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (U s').attach
          (fun a ↦ y ⟨⟨(s', a.1), a.2⟩, hs⟩) (hU s').attach
        have h1 : (U s').attach.inf' (hU s').attach (fun a ↦ y ⟨⟨(s', a.1), a.2⟩, hs⟩) =
            y ⟨⟨(s', a.1), a.2⟩, hs⟩ :=
          le_antisymm (Finset.inf'_le _ ha) (Finset.le_inf' _ _ hmin)
        rw [h1]
        exact Finset.inf'_le (fun b : {x // x ∈ U s'} ↦ y ⟨⟨(s', b.1), b.2⟩, hs⟩ + r) ha
      · refine Finset.le_inf' _ _ fun a ha ↦ ?_
        have := Finset.inf'_le (fun b : {x // x ∈ U s'} ↦ y ⟨⟨(s', b.1), b.2⟩, hs⟩) ha
        linarith
  -- the mass left among the nonterminal states is at most one
  have hmass : ∀ j : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar},
      ∑ s', p j.1.1.1 j.1.1.2 s' * (if s' = sbar then (0 : ℝ) else 1) ≤ 1 ∧
      0 ≤ ∑ s', p j.1.1.1 j.1.1.2 s' * (if s' = sbar then (0 : ℝ) else 1) := by
    intro j
    have h1 := hp1 _ _ j.1.2
    have hle : ∀ s', p j.1.1.1 j.1.1.2 s' * (if s' = sbar then (0 : ℝ) else 1) ≤
        p j.1.1.1 j.1.1.2 s' := fun s' ↦ by
      split_ifs
      · simp [hp0 _ _ s' j.1.2]
      · simp
    refine ⟨(Finset.sum_le_sum fun s' _ ↦ hle s').trans h1.le, Finset.sum_nonneg fun s' _ ↦ ?_⟩
    split_ifs
    · simp
    · simpa using hp0 _ _ s' j.1.2
  have hF_shift : ∀ y (r : ℝ) j, F (fun i ↦ y i + r) j =
      F y j + r * ∑ s', p j.1.1.1 j.1.1.2 s' * (if s' = sbar then (0 : ℝ) else 1) := by
    intro y r j
    simp only [hFdef, undiscountedQMap, hm_shift, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    split_ifs <;> ring
  have hmono : Monotone F := fun y y' h j ↦ by
    simp only [hFdef, undiscountedQMap]
    exact add_le_add le_rfl (Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (hm_mono h s') (hp0 _ _ s' j.1.2))
  have hcont : Continuous F := by
    refine continuous_pi fun j ↦ continuous_const.add (continuous_finsetSum _ fun s' _ ↦
      continuous_const.mul ?_)
    unfold minNonterminal
    split_ifs with hs
    · exact continuous_const
    · exact Continuous.finset_inf'_apply (hU s').attach
        (f := fun (a : {x // x ∈ U s'}) (q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ) ↦
          q ⟨⟨(s', a.1), a.2⟩, hs⟩) fun _ _ ↦ continuous_apply _
  have h4d : ∀ y (r : ℝ), 0 < r → (fun i ↦ F y i - r) ≤ F (fun i ↦ y i - r) ∧
      F (fun i ↦ y i - r) ≤ F (fun i ↦ y i + r) ∧ F (fun i ↦ y i + r) ≤ fun i ↦ F y i + r := by
    intro y r hr
    refine ⟨fun j ↦ ?_, hmono fun i ↦ by linarith, fun j ↦ ?_⟩
    · have := hF_shift y (-r) j
      simp only [← sub_eq_add_neg] at this
      rw [this]
      nlinarith [(hmass j).1, (hmass j).2]
    · rw [hF_shift y r j]
      nlinarith [(hmass j).1, (hmass j).2]
  have hconv := ae_tendsto_of_monotone (μ := μ) (ℱ := ℱ) hx (fun _ _ _ _ ↦ le_rfl)
    (Eventually.of_forall fun _ _ _ ↦ tendsto_id) (hxm 0).stronglyMeasurable hw_meas
    (fun j t ↦ ((hα j.1 t).stronglyMeasurable)) (fun _ _ _ ↦ measurable_const) hwn
    (hα01.mono fun ω h j t ↦ h j.1 t) (hα_div.mono fun ω h j ↦ h j.1)
    (hα_sq.mono fun ω h j n ↦ h j.1 n) hmono hcont hFx huniq h4d
    (hbdd.mono fun ω ⟨B, hB⟩ ↦ ⟨B, fun t j ↦ hB t j.1⟩)
  filter_upwards [hconv, hzero] with ω hω hz
  exact tendsto_of_tendsto_nonterminal (hz · ) (fun i hi ↦ by
    have hm : i.1.2 ∈ U sbar := hi ▸ i.2
    rw [hi]
    exact hQs _ hm) hω

/-- **Undiscounted Q-learning converges when its iterates stay bounded, with the planned hypotheses.
Let $S$ be a finite set of states with decidable equality, all of whose subsets are measurable,
containing a state $\bar s$; let each state $s$ have a finite nonempty set $U(s)$ of actions, and
let $p(s, a, s')$ be transition probabilities, nonnegative with $\sum_{s'} p(s, a, s') = 1$. For
each pair $(s, a)$ with $a \in U(s)$ let $\kappa_{s,a}$ be a probability measure on
$\mathbb R \times S$, the joint law of the cost and the next state, whose cost has a finite variance
and mean $\bar c(s, a)$ and whose next state has law $p(s, a, \cdot)$. The state $\bar s$ is
absorbing and cost-free: $p(\bar s, a, \bar s) = 1$ and the cost under $\kappa_{\bar s, a}$ is $0$
almost surely, for every $a \in U(\bar s)$. Suppose that some stationary policy with available
actions is proper and that every such policy which is not proper has $V^\pi(s) = +\infty$ for at
least one state $s$. On a probability space with a filtration $(\mathcal F_t)$, let $Q_0$, indexed
by the pairs $(s, a)$ with $a \in U(s)$, be $\mathcal F_0$-measurable with $Q_0(\bar s, a) = 0$; for
every time $t$ and pair $i$, let the step $\alpha_i(t) \in [0, 1]$ be $\mathcal F_t$-measurable and
the sample $(C_i(t), Y_i(t))$ be $\mathcal F_{t+1}$-measurable with law $\kappa_i$, the samples of
time $t$ being independent of each other and of $\mathcal F_t$. Let
$Q_{t+1}(i) = Q_t(i) + \alpha_i(t)(C_i(t) + m_t(Y_i(t)) - Q_t(i))$, where
$m_t(s') = \min_{a' \in U(s')} Q_t(s', a')$. If almost surely $\sum_t \alpha_i(t) = \infty$ for
every pair, every partial sum of $\alpha_i(t)^2$ is at most a deterministic constant, and the
sequence $(Q_t)$ is bounded, then almost surely $Q_t \to Q^*$, at every pair, those at $\bar s$
included.**

Of the independence of the samples of one time, only the independence of each sample from
$\mathcal F_t$ is used.

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning
16 (1994), Section 7, Theorem 4(c), in substance. -/
theorem ae_tendsto_optimalCostQ_of_iIndep_samples_of_bounded [MeasurableSpace S]
    [MeasurableSingletonClass S] (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ}
    {c : S → A → ℝ} (hp0 : ∀ s a s', 0 ≤ p s a s') (hp1 : ∀ s a, ∑ s', p s a s' = 1)
    {κ : S → A → Measure (ℝ × S)} (hκ : ∀ s a, a ∈ U s → IsProbabilityMeasure (κ s a))
    (hκvar : ∀ s a, a ∈ U s → evariance (fun z : ℝ × S ↦ z.1) (κ s a) < ∞)
    (hκc : ∀ s a, a ∈ U s → ∫ z, z.1 ∂(κ s a) = c s a)
    (hκp : ∀ s a, a ∈ U s → ∀ s', (κ s a).real (univ ×ˢ {s'}) = p s a s')
    (habs : ∀ a ∈ U sbar, p sbar a sbar = 1) (hfree : ∀ a ∈ U sbar, ∀ᵐ z ∂(κ sbar a), z.1 = 0)
    (hsome : ∃ π : S → A, (∀ s, π s ∈ U s) ∧ IsProperPolicy p sbar π)
    (himp : ∀ π : S → A, (∀ s, π s ∈ U s) → ¬ IsProperPolicy p sbar π →
      ∃ s, costToGo p c π s = ⊤)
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
    {K : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ K)
    (hbdd : ∀ᵐ ω ∂μ, ∃ B, ∀ t i, |Q t ω i| ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Q t ω) atTop (𝓝 fun i ↦ optimalCostQ p c U i.1.1 i.1.2) :=
  (ae_tendsto_optimalCostQ_of_bounded hU (fun s a s' _ ↦ hp0 s a s') (fun s a _ ↦ hp1 s a) hκ
    (fun s a ha ↦ by
      have := hκ s a ha
      exact ((evariance_lt_top_iff_memLp measurable_fst.aestronglyMeasurable).1
        (hκvar s a ha)).integrable_sq) hκc hκp habs hfree hsome himp
    hQ0 hQ0s hα hCY hlaw
    (fun i t ↦ (hind t).indep (i := none) (j := some i) (Option.some_ne_none i).symm) hQ
    (ae_of_all _ fun ω i t ↦ hα01 i t ω) hα_div hα_sq hbdd).2

end Cslib.MachineLearning.StochasticApproximation.QLearning
