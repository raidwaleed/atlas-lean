/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.SampledQLearningNoise
public import CSLibExt.MachineLearning.StochasticApproximation.QLearning

/-!
# Discounted TD(0) with sampled rewards and transitions

Let $M$ be a stochastic Markov decision process with finitely many states, $0 \le \gamma < 1$
and $\pi$ a deterministic stationary policy, and let $\kappa_s$ be, for each state $s$, the joint
law of a reward with a finite second moment and mean $r(s, \pi(s))$ and of a next state with law
$P(s, \pi(s), \cdot)$. TD(0) with samples $(R_s(t), Y_s(t))$ of law $\kappa_s$, independent of the
past, updates every state by
$$
V_{t+1}(s) = V_t(s) + \alpha_s(t)\bigl(R_s(t) + \gamma V_t(Y_s(t)) - V_t(s)\bigr).
$$
With steps in $[0, 1]$ whose sums diverge and whose sums of squares are bounded by a
deterministic constant, $V_t \to V^\pi$ almost surely.

* `ae_tendsto_policyValue_of_samples`: the statement above.

## Proof

The update is the asynchronous iteration of the Bellman operator `policyBellman` of $\pi$ with no
delays and noise $w_s(t) = R_s(t) + \gamma V_t(Y_s(t)) - (T^\pi V_t)(s)$, the centred target of
`SampledQLearningNoise` with the summary $v(s')$. Its noise contract, with the envelope
$2\sigma_s^2 + 2\|V_t\|^2$, is `isCenteredNoise_centredTarget`, and the theorem is
`ae_tendsto_policyValue`.

## References

* J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16
  (1994), Section 7: the algorithm (26) and Theorem 4(a), pp. 198–200, for the problem in which
  each state $s$ has the single action $\pi(s)$.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.SampledNoise
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

/-- **Discounted TD(0) with sampled rewards and transitions converges. Let $M$ be a Markov
decision process with a finite set of states $S$, all of whose subsets are measurable, a set of
actions and stochastic transition probabilities $P(s, a, s')$; let $0 \le \gamma < 1$ and $\pi$ a
deterministic stationary policy. For each state $s$ let $\kappa_s$ be a probability measure on
$\mathbb R \times S$ whose reward has a finite second moment and mean $r(s, \pi(s))$, the reward of
$M$, and whose next state has law $P(s, \pi(s), \cdot)$. On a probability space with a
filtration $(\mathcal F_t)$, let $V_0$ be $\mathcal F_0$-measurable; for every time $t$ and state
$s$, let the step $\alpha_s(t)$ be $\mathcal F_t$-measurable and the sample $(R_s(t), Y_s(t))$ be
$\mathcal F_{t+1}$-measurable with law $\kappa_s$ and independent of $\mathcal F_t$. Let
$V_{t+1}(s) = V_t(s) + \alpha_s(t)(R_s(t) + \gamma V_t(Y_s(t)) - V_t(s))$. Suppose that almost
surely every step lies in $[0, 1]$, $\sum_t \alpha_s(t) = \infty$ for every state, and every
partial sum of $\alpha_s(t)^2$ is at most a deterministic $C$. Then almost surely
$V_t \to V^\pi$, the value of $\pi$.**

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine
Learning 16 (1994), Theorem 4(a), for one action per state, in substance. -/
theorem ae_tendsto_policyValue_of_samples {Ω S A : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (κ : S → Measure (ℝ × S))
    [∀ s, IsProbabilityMeasure (κ s)] (hκ2 : ∀ s, Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ s))
    (hκP : ∀ s s', (κ s).real (univ ×ˢ {s'}) = M.prob s (π s) s')
    (hκr : ∀ s, M.reward s (π s) = ∫ z, z.1 ∂(κ s))
    {V : ℕ → Ω → S → ℝ} {α R : S → ℕ → Ω → ℝ} {Y : S → ℕ → Ω → S}
    (hV0 : Measurable[ℱ 0] (V 0)) (hα : ∀ s t, Measurable[ℱ t] (α s t))
    (hRY : ∀ s t, Measurable[ℱ (t + 1)] fun ω ↦ (R s t ω, Y s t ω))
    (hlaw : ∀ s t, μ.map (fun ω ↦ (R s t ω, Y s t ω)) = κ s)
    (hind : ∀ s t,
      Indep (ℱ t) (MeasurableSpace.comap (fun ω ↦ (R s t ω, Y s t ω)) inferInstance) μ)
    (hV : ∀ t ω s, V (t + 1) ω s =
      V t ω s + α s t ω * (R s t ω + γ * V t ω (Y s t ω) - V t ω s))
    (hα01 : ∀ᵐ ω ∂μ, ∀ s t, α s t ω ∈ Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ s, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α s t ω) atTop atTop)
    {C : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ s n, ∑ t ∈ Finset.range n, α s t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ V t ω) atTop (𝓝 (policyValue M γ hM hγ0 hγ1 π)) := by
  -- the noise is the centred sampled target, with the value at the next state as summary
  set w : S → ℕ → Ω → ℝ := fun s t ω ↦
    centredTarget (κ s) γ (fun v s' ↦ v s') (V t ω) (R s t ω, Y s t ω) with hw
  have hgm : ∀ s' : S, Measurable fun v : S → ℝ ↦ v s' := fun s' ↦ measurable_pi_apply s'
  have hgb : ∀ (v : S → ℝ) (s' : S), |v s'| ≤ ‖v‖ := fun v s' ↦ by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v s'
  have hg : Measurable fun x : (S → ℝ) × S ↦ x.1 x.2 :=
    measurable_from_prod_countable_left fun s' ↦ hgm s'
  -- the iterates are adapted
  have hVm : ∀ t, Measurable[ℱ t] (V t) := by
    intro t
    induction t with
    | zero => exact hV0
    | succ t ih =>
      have hle := ℱ.mono (Nat.le_succ t)
      refine @Measurable.of_eval _ _ _ (ℱ (t + 1)) _ _ fun s ↦ ?_
      simp_rw [hV t _ s]
      have hVt : Measurable[ℱ (t + 1)] (V t) := ih.mono hle le_rfl
      have hR : Measurable[ℱ (t + 1)] (R s t) := (hRY s t).fst
      have hY : Measurable[ℱ (t + 1)] (Y s t) := (hRY s t).snd
      have hnext : Measurable[ℱ (t + 1)] fun ω ↦ V t ω (Y s t ω) := hg.comp (hVt.prodMk hY)
      exact (measurable_pi_apply s).comp hVt |>.add (((hα s t).mono hle le_rfl).mul
        ((hR.add (hnext.const_mul γ)).sub ((measurable_pi_apply s).comp hVt)))
  have hx : IsAsyncIteration (policyBellman M γ π) α w (fun _ _ t _ ↦ t) V := by
    intro t ω s
    rw [hV t ω s]
    simp only [hw, centredTarget, policyBellman, qValue]
    rw [hκr s]
    simp_rw [hκP s]
    have hd : delayedState V (fun _ _ t _ ↦ t) s t ω = V t ω := rfl
    rw [hd]
    ring
  have hτ_lim : ∀ᵐ ω ∂μ, ∀ i j : S,
      Tendsto (fun t ↦ (fun _ _ t _ ↦ t : S → S → ℕ → Ω → ℕ) i j t ω) atTop atTop :=
    Eventually.of_forall fun _ _ _ ↦ tendsto_id
  -- the noise contract, with the envelope `Ae + 2 M₁(t)²`
  set Ae := ∑ s : S, 2 * ∫ z, (z.1 - ∫ x, x.1 ∂(κ s)) ^ 2 ∂(κ s)
  have hwn : ∀ s t, IsCenteredNoise (ℱ t) μ (w s t)
      fun ω ↦ Ae + 2 * runMax (fun _ ↦ 1) (fun u ↦ V u ω) t ^ 2 := by
    intro s t
    have h := isCenteredNoise_centredTarget (ℱ.le t) (hVm t) ((hRY s t).mono (ℱ.le _) le_rfl)
      (hlaw s t) (hind s t) (hκ2 s) hγ0 hγ1.le (g := fun v s' ↦ v s') hgm hgb
    refine isCenteredNoise_of_envelope_le h fun ω ↦ ?_
    have hσ : ∀ u : S, 0 ≤ 2 * ∫ z, (z.1 - ∫ x, x.1 ∂(κ u)) ^ 2 ∂(κ u) := fun u ↦
      mul_nonneg zero_le_two (integral_nonneg fun z ↦ sq_nonneg _)
    have h1 := Finset.single_le_sum (fun u _ ↦ hσ u) (Finset.mem_univ s)
    have h2 : ‖V t ω‖ ≤ runMax (fun _ ↦ 1) (fun u ↦ V u ω) t := by
      rw [← weightedMaxNorm_one_eq_norm]
      exact weightedMaxNorm_le_runMax (fun _ ↦ 1) (fun u ↦ V u ω) (le_refl t)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  exact ae_tendsto_policyValue hx (fun _ _ _ _ ↦ le_rfl) hτ_lim hV0.stronglyMeasurable
    (fun s t ↦ (measurable_centredTarget_of_le (ℱ.mono (Nat.le_succ t)) (hVm t) (hRY s t)
      hgm).stronglyMeasurable)
    (fun s t ↦ (hα s t).stronglyMeasurable) (fun _ _ _ ↦ measurable_const) hM hγ0 hγ1 hwn
    hα01 hα_div hα_sq

/-- **Discounted TD(0) with sampled rewards and transitions converges, with the planned hypotheses.
Let $M$ be a Markov decision process with a finite nonempty set of states $S$, all of whose subsets
are measurable, a set of actions and stochastic transition probabilities $P(s, a, s')$; let
$0 \le \gamma < 1$ and $\pi$ a deterministic stationary policy. For each state $s$ let $\kappa_s$ be
a probability measure on $\mathbb R \times S$ whose reward has a finite second moment and mean
$r(s, \pi(s))$, the reward of $M$, and whose next state has law $P(s, \pi(s), \cdot)$. On a
probability space with a filtration $(\mathcal F_t)$, let $V_0$ be $\mathcal F_0$-measurable; for
every time $t$ and state $s$, let the step $\alpha_s(t) \in [0, 1]$ be $\mathcal F_t$-measurable and
the sample $(R_s(t), Y_s(t))$ be $\mathcal F_{t+1}$-measurable with law $\kappa_s$, the samples of
time $t$ being independent of each other and of $\mathcal F_t$. Let
$V_{t+1}(s) = V_t(s) + \alpha_s(t)(R_s(t) + \gamma V_t(Y_s(t)) - V_t(s))$. If almost surely
$\sum_t \alpha_s(t) = \infty$ for every state and every partial sum of $\alpha_s(t)^2$ is at most a
deterministic $C$, then almost surely $V_t \to V^\pi$, the value of $\pi$.**

The hypothesis that $S$ is nonempty is kept from the planned statement and is not used; of the
independence of the samples of one time, only the independence of each sample from $\mathcal F_t$ is
used.

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning
16 (1994), Theorem 4(a), for one action per state, in substance. -/
theorem ae_tendsto_policyValue_of_iIndep_samples {Ω S A : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] (_hS : Nonempty S)
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (κ : S → Measure (ℝ × S))
    [∀ s, IsProbabilityMeasure (κ s)] (hκ2 : ∀ s, Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ s))
    (hκP : ∀ s s', (κ s).real (univ ×ˢ {s'}) = M.prob s (π s) s')
    (hκr : ∀ s, M.reward s (π s) = ∫ z, z.1 ∂(κ s))
    {V : ℕ → Ω → S → ℝ} {α R : S → ℕ → Ω → ℝ} {Y : S → ℕ → Ω → S}
    (hV0 : Measurable[ℱ 0] (V 0)) (hα : ∀ s t, Measurable[ℱ t] (α s t))
    (hα01 : ∀ s t ω, α s t ω ∈ Icc (0 : ℝ) 1)
    (hRY : ∀ s t, Measurable[ℱ (t + 1)] fun ω ↦ (R s t ω, Y s t ω))
    (hlaw : ∀ s t, μ.map (fun ω ↦ (R s t ω, Y s t ω)) = κ s)
    (hind : ∀ t, iIndep (fun j : Option S ↦ j.elim (ℱ t)
      fun s ↦ MeasurableSpace.comap (fun ω ↦ (R s t ω, Y s t ω)) inferInstance) μ)
    (hV : ∀ t ω s, V (t + 1) ω s =
      V t ω s + α s t ω * (R s t ω + γ * V t ω (Y s t ω) - V t ω s))
    (hα_div : ∀ᵐ ω ∂μ, ∀ s, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α s t ω) atTop atTop)
    {C : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ s n, ∑ t ∈ Finset.range n, α s t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ V t ω) atTop (𝓝 (policyValue M γ hM hγ0 hγ1 π)) :=
  ae_tendsto_policyValue_of_samples hM hγ0 hγ1 π κ hκ2 hκP hκr hV0 hα hRY hlaw
    (fun s t ↦ (hind t).indep (i := none) (j := some s) (Option.some_ne_none s).symm) hV
    (ae_of_all _ fun ω s t ↦ hα01 s t ω) hα_div hα_sq

end Cslib.MachineLearning.StochasticApproximation.QLearning
