/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.SampledQLearningNoise
public import CSLibExt.MachineLearning.StochasticApproximation.QLearning
public import CSLibExt.Algorithms.Lean.MDP.RewardTransitionKernel

/-!
# Discounted Q-learning with sampled rewards and transitions

Let $M$ be a stochastic Markov decision process with finitely many states and actions and
$0 \le \gamma < 1$, and let a reward–transition kernel give, for each pair $i = (s, a)$, the joint
law $\kappa_i$ of a reward with a finite second moment and mean $r(s, a)$ and of a next state with
law $P(s, a, \cdot)$. Q-learning with samples $(R_i(t), Y_i(t))$ of law $\kappa_i$, independent of
the past, updates every pair by
$$
Q_{t+1}(s, a) = Q_t(s, a) + \alpha_i(t)\Bigl(R_i(t) + \gamma\max_{a'} Q_t(Y_i(t), a') -
Q_t(s, a)\Bigr).
$$
With steps in $[0, 1]$ whose sums diverge and whose sums of squares are bounded by a
deterministic constant, $Q_t \to Q^*$ almost surely.

* `ae_tendsto_optimalQ_of_samples`: the statement above.

## Proof

The update is the asynchronous iteration of the Bellman optimality operator `qBellman` with no
delays and noise $w_i(t) = R_i(t) + \gamma\max_{a'} Q_t(Y_i(t), a') - (TQ_t)(i)$, the centred
target of `SampledQLearningNoise` with the summary $\max_{a'} q(s', a')$. Its noise contract, with
the envelope $2\sigma_i^2 + 2\|Q_t\|^2$, is `isCenteredNoise_centredTarget`, and the theorem is
`ae_tendsto_optimalQ`.

## References

* J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16
  (1994), Section 7: the algorithm (26) and Theorem 4(a), pp. 198–200.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.SampledNoise
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

-- the maximum over the actions is bounded by the maximum norm
private theorem abs_qMax_le (q : S × A → ℝ) (s : S) : |qMax q s| ≤ ‖q‖ := by
  have h := abs_qMax_sub_le (Q := q) (Q' := 0) (d := ‖q‖) (fun p ↦ by
    rw [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
    exact norm_le_pi_norm q p) s
  have h0 : qMax (0 : S × A → ℝ) s = 0 := by simp [qMax]
  rwa [h0, sub_zero] at h

omit [Fintype S] in
-- the maximum over the actions is measurable in the action values
private theorem measurable_qMax (s : S) : Measurable fun q : S × A → ℝ ↦ qMax q s := by
  have := Finset.measurable_sup' (Finset.univ_nonempty (α := A))
    (f := fun (b : A) (q : S × A → ℝ) ↦ q (s, b)) fun b _ ↦ measurable_pi_apply _
  convert this using 1
  funext q
  rw [Finset.sup'_apply]
  rfl

/-- **Discounted Q-learning with sampled rewards and transitions converges. Let $M$ be a
Markov decision process with a finite set of states $S$, all of whose subsets are measurable, a
finite nonempty set of actions $A$ and stochastic transition probabilities $P(s, a, s')$; let
$0 \le \gamma < 1$. Let $\kappa$ be a reward–transition kernel such that for every pair
$i = (s, a)$ the reward under $\kappa_i$ has a finite second moment and mean $r(s, a)$, the reward
of $M$, and the next state has law $P(s, a, \cdot)$. On a probability space with a filtration
$(\mathcal F_t)$, let $Q_0$ be $\mathcal F_0$-measurable; for every time $t$ and pair $i$, let the
step $\alpha_i(t)$ be $\mathcal F_t$-measurable and the sample $(R_i(t), Y_i(t))$ be
$\mathcal F_{t+1}$-measurable with law $\kappa_i$ and independent of $\mathcal F_t$. Let
$Q_{t+1}(i) = Q_t(i) + \alpha_i(t)(R_i(t) + \gamma\max_{a'} Q_t(Y_i(t), a') - Q_t(i))$. Suppose
that almost surely every step lies in $[0, 1]$, $\sum_t \alpha_i(t) = \infty$ for every pair, and
every partial sum of $\alpha_i(t)^2$ is at most a deterministic $C$. Then almost surely
$Q_t \to Q^*$.**

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine
Learning 16 (1994), Theorem 4(a), in substance. -/
theorem ae_tendsto_optimalQ_of_samples {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [MeasurableSpace S]
    [MeasurableSingletonClass S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (κ : RewardTransitionKernel S A)
    (hκ2 : ∀ s a, Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ.law s a))
    (hκP : ∀ s a s', (κ.law s a).real (univ ×ˢ {s'}) = M.prob s a s')
    (hκr : ∀ s a, M.reward s a = ∫ z, z.1 ∂(κ.law s a))
    {Q : ℕ → Ω → S × A → ℝ} {α R : S × A → ℕ → Ω → ℝ} {Y : S × A → ℕ → Ω → S}
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hα : ∀ i t, Measurable[ℱ t] (α i t))
    (hRY : ∀ i t, Measurable[ℱ (t + 1)] fun ω ↦ (R i t ω, Y i t ω))
    (hlaw : ∀ i t, μ.map (fun ω ↦ (R i t ω, Y i t ω)) = κ.law i.1 i.2)
    (hind : ∀ i t,
      Indep (ℱ t) (MeasurableSpace.comap (fun ω ↦ (R i t ω, Y i t ω)) inferInstance) μ)
    (hQ : ∀ t ω i, Q (t + 1) ω i =
      Q t ω i + α i t ω * (R i t ω + γ * qMax (Q t ω) (Y i t ω) - Q t ω i))
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    {C : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  -- the noise is the centred sampled target
  set w : S × A → ℕ → Ω → ℝ := fun i t ω ↦
    centredTarget (κ.law i.1 i.2) γ (fun q s ↦ qMax q s) (Q t ω) (R i t ω, Y i t ω) with hw
  have hg : Measurable fun x : (S × A → ℝ) × S ↦ qMax x.1 x.2 :=
    measurable_from_prod_countable_left fun s ↦ measurable_qMax s
  -- the iterates are adapted
  have hQm : ∀ t, Measurable[ℱ t] (Q t) := by
    intro t
    induction t with
    | zero => exact hQ0
    | succ t ih =>
      have hle := ℱ.mono (Nat.le_succ t)
      refine @Measurable.of_eval _ _ _ (ℱ (t + 1)) _ _ fun i ↦ ?_
      simp_rw [hQ t _ i]
      have hQt : Measurable[ℱ (t + 1)] (Q t) := ih.mono hle le_rfl
      have hR : Measurable[ℱ (t + 1)] (R i t) := (hRY i t).fst
      have hY : Measurable[ℱ (t + 1)] (Y i t) := (hRY i t).snd
      have hmax : Measurable[ℱ (t + 1)] fun ω ↦ qMax (Q t ω) (Y i t ω) :=
        hg.comp (hQt.prodMk hY)
      exact (measurable_pi_apply i).comp hQt |>.add (((hα i t).mono hle le_rfl).mul
        ((hR.add (hmax.const_mul γ)).sub ((measurable_pi_apply i).comp hQt)))
  have hx : IsAsyncIteration (qBellman M γ : (S × A → ℝ) → S × A → ℝ) α w
      (fun _ _ t _ ↦ t) Q := by
    intro t ω i
    rw [hQ t ω i]
    simp only [hw, centredTarget, qBellman, qValue]
    rw [hκr i.1 i.2]
    simp_rw [hκP i.1 i.2]
    have hd : delayedState Q (fun _ _ t _ ↦ t) i t ω = Q t ω := rfl
    rw [hd]
    ring
  have hτ_lim : ∀ᵐ ω ∂μ, ∀ i j : S × A,
      Tendsto (fun t ↦ (fun _ _ t _ ↦ t : S × A → S × A → ℕ → Ω → ℕ) i j t ω) atTop atTop :=
    Eventually.of_forall fun _ _ _ ↦ tendsto_id
  -- the noise contract, with the envelope `Ae + 2 M₁(t)²`
  set Ae := ∑ i : S × A, 2 * ∫ z, (z.1 - ∫ x, x.1 ∂(κ.law i.1 i.2)) ^ 2 ∂(κ.law i.1 i.2)
  have hwn : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω ↦ Ae + 2 * runMax (fun _ ↦ 1) (fun s ↦ Q s ω) t ^ 2 := by
    intro i t
    have h := isCenteredNoise_centredTarget (ℱ.le t) (hQm t) ((hRY i t).mono (ℱ.le _) le_rfl)
      (hlaw i t) (hind i t) (hκ2 i.1 i.2) hγ0 hγ1.le (g := fun q s ↦ qMax q s)
      (fun s ↦ measurable_qMax s) (fun q s ↦ abs_qMax_le q s)
    refine isCenteredNoise_of_envelope_le h fun ω ↦ ?_
    have hσ : ∀ j : S × A,
        0 ≤ 2 * ∫ z, (z.1 - ∫ x, x.1 ∂(κ.law j.1 j.2)) ^ 2 ∂(κ.law j.1 j.2) := fun j ↦
      mul_nonneg zero_le_two (integral_nonneg fun z ↦ sq_nonneg _)
    have h1 := Finset.single_le_sum (fun j _ ↦ hσ j) (Finset.mem_univ i)
    have h2 : ‖Q t ω‖ ≤ runMax (fun _ ↦ 1) (fun s ↦ Q s ω) t := by
      rw [← weightedMaxNorm_one_eq_norm]
      exact weightedMaxNorm_le_runMax (fun _ ↦ 1) (fun s ↦ Q s ω) (le_refl t)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  exact ae_tendsto_optimalQ hx (fun _ _ _ _ ↦ le_rfl) hτ_lim (hQ0.stronglyMeasurable)
    (fun i t ↦ (measurable_centredTarget_of_le (ℱ.mono (Nat.le_succ t)) (hQm t) (hRY i t)
      (fun s ↦ measurable_qMax s)).stronglyMeasurable)
    (fun i t ↦ (hα i t).stronglyMeasurable) (fun _ _ _ ↦ measurable_const) hM hγ0 hγ1 hwn
    hα01 hα_div hα_sq

/-- **Discounted Q-learning with sampled rewards and transitions converges, with the planned
hypotheses. Let $M$ be a Markov decision process with a finite nonempty set of states $S$, all of
whose subsets are measurable, a finite nonempty set of actions $A$ and stochastic transition
probabilities $P(s, a, s')$; let $0 \le \gamma < 1$. Let $\kappa$ be a reward–transition kernel such
that for every pair $i = (s, a)$ the reward under $\kappa_i$ has a finite second moment and mean
$r(s, a)$, the reward of $M$, and the next state has law $P(s, a, \cdot)$. On a probability space
with a filtration $(\mathcal F_t)$, let $Q_0$ be $\mathcal F_0$-measurable; for every time $t$ and
pair $i$, let the step $\alpha_i(t) \in [0, 1]$ be $\mathcal F_t$-measurable and the sample
$(R_i(t), Y_i(t))$ be $\mathcal F_{t+1}$-measurable with law $\kappa_i$, the samples of time $t$
being independent of each other and of $\mathcal F_t$. Let
$Q_{t+1}(i) = Q_t(i) + \alpha_i(t)(R_i(t) + \gamma\max_{a'} Q_t(Y_i(t), a') - Q_t(i))$. If almost
surely $\sum_t \alpha_i(t) = \infty$ for every pair and every partial sum of $\alpha_i(t)^2$ is at
most a deterministic $C$, then almost surely $Q_t \to Q^*$.**

The hypothesis that $S$ is nonempty is kept from the planned statement and is not used; of the
independence of the samples of one time, only the independence of each sample from $\mathcal F_t$ is
used.

Source: J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning
16 (1994), Theorem 4(a), in substance. -/
theorem ae_tendsto_optimalQ_of_iIndep_samples {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} (_hS : Nonempty S)
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (κ : RewardTransitionKernel S A)
    (hκ2 : ∀ s a, Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ.law s a))
    (hκP : ∀ s a s', (κ.law s a).real (univ ×ˢ {s'}) = M.prob s a s')
    (hκr : ∀ s a, M.reward s a = ∫ z, z.1 ∂(κ.law s a))
    {Q : ℕ → Ω → S × A → ℝ} {α R : S × A → ℕ → Ω → ℝ} {Y : S × A → ℕ → Ω → S}
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hα : ∀ i t, Measurable[ℱ t] (α i t))
    (hα01 : ∀ i t ω, α i t ω ∈ Icc (0 : ℝ) 1)
    (hRY : ∀ i t, Measurable[ℱ (t + 1)] fun ω ↦ (R i t ω, Y i t ω))
    (hlaw : ∀ i t, μ.map (fun ω ↦ (R i t ω, Y i t ω)) = κ.law i.1 i.2)
    (hind : ∀ t, iIndep (fun j : Option (S × A) ↦ j.elim (ℱ t)
      fun i ↦ MeasurableSpace.comap (fun ω ↦ (R i t ω, Y i t ω)) inferInstance) μ)
    (hQ : ∀ t ω i, Q (t + 1) ω i =
      Q t ω i + α i t ω * (R i t ω + γ * qMax (Q t ω) (Y i t ω) - Q t ω i))
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    {C : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) :=
  ae_tendsto_optimalQ_of_samples hM hγ0 hγ1 κ hκ2 hκP hκr hQ0 hα hRY hlaw
    (fun i t ↦ (hind t).indep (i := none) (j := some i) (Option.some_ne_none i).symm) hQ
    (ae_of_all _ fun ω i t ↦ hα01 i t ω) hα_div hα_sq

end Cslib.MachineLearning.StochasticApproximation.QLearning
