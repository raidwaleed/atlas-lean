/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.MeasureTheory.Measure.Real
import CSLibExt.Algorithms.Lean.MDP.ImitationValueGap
import Mathlib.Tactic

/-!
# Probably approximately correct estimates of the optimal action values

A class of discounted decision processes shares its states, a set $Z$ of available state-action
pairs and a discount $0 \le \gamma < 1$. For one process $M$ of the class, the optimal action value
$Q^*_M(x, a)$ is the largest value of taking $a$ at $x$ and then following a deterministic
stationary policy that uses only available pairs ($0$ when there is no such policy). An experiment,
run with $M$, outputs an estimate $\hat Q$ of these values. For an accuracy $\varepsilon$ and a
failure probability $\delta$, the estimate is $(\varepsilon, \delta)$-correct on the class when, for
every process $M$ of the class, $|\hat Q(z) - Q^*_M(z)| \le \varepsilon$ at all available pairs $z$
at once with probability at least $1 - \delta$.

**Setting.** The states $S$ and actions $A$ are finite, with at least one action; the processes are
`MDP`s with stochastic transitions and real rewards. A reward at time $j \ge 0$ has weight
$\gamma^j$: the value of the policy $\sigma$ is the fixed point of its Bellman operator, and the
action value of $(x, a)$ against it is $r(x, a) + \gamma \sum_y P(y \mid x, a) V^\sigma(y)$. The
experiment is a measure $P_M$ on a measurable space for each process $M$, the law of the outcome
when it is a probability measure, and the estimate is a function of the outcome. The measure of the
event of accuracy is its real value under $P_M$: the outer measure when the event is not measurable,
with an infinite value read as $0$; the event is measurable when the estimate is measurable at each
available pair.

* `availableOptimalQ`: the optimal action value over the deterministic stationary policies that use
  only available pairs, which is $0$ when no such policy exists.
* `IsPACCorrect`: the $(\varepsilon, \delta)$-correctness of an estimate on a class.
* `availableOptimalQ_eq_qValue_of_policyValue_eq`, `availableOptimalQ_univ`: when a policy that uses
  only available pairs has the optimal value $V^*$, the optimal action value over such policies is
  $r(x, a) + \gamma \sum_y P(y \mid x, a) V^*(y)$ at every pair; this holds when every pair is
  available, and then it is the fixed point $Q^*$ of the optimality operator on action values.
* `availableOptimalQ_mem_Icc`: with rewards in $[0, 1]$ it lies in $[0, 1/(1 - \gamma)]$.
* `IsPACCorrect.mono`, `isPACCorrect_of_one_le`: correctness at $(\varepsilon, \delta)$ gives it at
  every larger accuracy and failure probability, for finite measures, and every estimate is correct
  when $\delta \ge 1$.

**Reading.** With one state, one action, its pair available, reward $1$ and $\gamma = 1/2$ the
optimal action value is $2$; with every pair available and a probability measure, an estimate that
equals $Q^*$ on every outcome is $(0, 0)$-correct on the class of one process (tests).

## References

* M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
  reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349.
-/

@[expose] public section

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExt.Algorithms.Lean.MDP.PACCorrectness

variable {S A : Type*} [Fintype S]

/-- **The optimal action value over the deterministic stationary policies that use only available
pairs: for a decision process $M$ with finitely many states, stochastic transitions and real
rewards, a discount $0 \le \gamma < 1$, a set $Z$ of available state-action pairs and a pair
$(x, a)$, the supremum of $r(x, a) + \gamma \sum_y P(y \mid x, a) V^\sigma(y)$ over the
deterministic stationary policies $\sigma$ with $(s, \sigma(s)) \in Z$ at every state $s$, where
$V^\sigma$ is the value of $\sigma$; it is $0$ when there is no such policy.** The quantity in the
supremum is the value of taking $a$ at $x$ and then following $\sigma$, a reward at time $j$ having
weight $\gamma^j$; with no such policy the supremum of the empty family is $0$. With infinitely many
actions the values may be unbounded above; the supremum is then $0$ as well, the value that Lean
gives to a real supremum that does not exist. Only the policy followed after $(x, a)$ is restricted:
the pair $(x, a)$ itself need not be available.

Source: M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349, §2, Assumption
1 and footnote 3; written here for a set of available pairs. -/
noncomputable def availableOptimalQ (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (Z : Set (S × A)) (z : S × A) : ℝ :=
  ⨆ σ : {σ : S → A // ∀ s, (s, σ s) ∈ Z}, qValue M γ (policyValue M γ hM hγ0 hγ1 σ.1) z.1 z.2

/-- **$(\varepsilon, \delta)$-correctness of an estimate on a class: for decision processes $M_i$,
one for each $i$, with finitely many states, stochastic transitions, real rewards, a common discount
$0 \le \gamma < 1$ and a common finite set $Z$ of available pairs, a measure $P_i$ on a measurable
space $\Omega$ for each $i$ and an estimate $\hat Q(\omega, z)$, the event that
$|\hat Q(\omega, z) - Q^*_{M_i}(z)| \le \varepsilon$ at all $z \in Z$ at once has $P_i$-measure at
least $1 - \delta$ for every $i$, where $Q^*_{M_i}$ is the optimal action value over the
deterministic stationary policies that use only pairs of $Z$.** For probability measures, $P_i$ is
the law of the experiment run with $M_i$ and the measure of an event its probability. The
$P_i$-measure of a set is its real value under $P_i$: for an event that is not measurable it is the
outer measure, and an infinite value is read as $0$. The event is measurable when each estimate
$\hat Q(\cdot, z)$, $z \in Z$, is measurable.

Source: M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349, Definition
1. -/
def IsPACCorrect {ι Ω : Type*} [MeasurableSpace Ω] (M : ι → MDP S A ℝ)
    (hM : ∀ i, (M i).Stochastic) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Z : Finset (S × A))
    (P : ι → Measure Ω) (Q : Ω → S × A → ℝ) (ε δ : ℝ) : Prop :=
  ∀ i, 1 - δ ≤ (P i).real
    {ω | ∀ z ∈ Z, |Q ω z - availableOptimalQ (M i) γ (hM i) hγ0 hγ1 (Z : Set (S × A)) z| ≤ ε}

variable {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-- **For a decision process with finitely many states and actions, at least one action, stochastic
transitions, real rewards, a discount $0 \le \gamma < 1$ and a set $Z$ of available pairs, if a
deterministic stationary policy $\sigma$ with $(s, \sigma(s)) \in Z$ at every state has the optimal
value $V^*$, then at every pair $(x, a)$ the optimal action value over the policies that use only
pairs of $Z$ is $r(x, a) + \gamma \sum_y P(y \mid x, a) V^*(y)$.**

Source: derived here. -/
theorem availableOptimalQ_eq_qValue_of_policyValue_eq [Fintype A] [Nonempty A] {Z : Set (S × A)}
    (σ : S → A) (hσ : ∀ s, (s, σ s) ∈ Z)
    (hopt : policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1) (z : S × A) :
    availableOptimalQ M γ hM hγ0 hγ1 Z z = qValue M γ (optimalValue M γ hM hγ0 hγ1) z.1 z.2 := by
  have : Nonempty {τ : S → A // ∀ s, (s, τ s) ∈ Z} := ⟨⟨σ, hσ⟩⟩
  refine le_antisymm (ciSup_le fun τ => ?_) ?_
  · exact qValue_mono hM hγ0 (policyValue_le_optimalValue hM hγ0 hγ1 τ.1) z.1 z.2
  · rw [← hopt]
    exact le_ciSup (Finite.bddAbove_range fun τ : {τ : S → A // ∀ s, (s, τ s) ∈ Z} =>
      qValue M γ (policyValue M γ hM hγ0 hγ1 τ.1) z.1 z.2) ⟨σ, hσ⟩

/-- **For a decision process with finitely many states and actions, at least one action, stochastic
transitions, real rewards and a discount $0 \le \gamma < 1$, with every pair available the optimal
action value over the deterministic stationary policies is, at every pair $(x, a)$, the fixed point
$Q^*$ of the optimality operator on action values, and equals
$r(x, a) + \gamma \sum_y P(y \mid x, a) V^*(y)$.**

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
§2. -/
theorem availableOptimalQ_univ [Fintype A] [Nonempty A] (z : S × A) :
    availableOptimalQ M γ hM hγ0 hγ1 Set.univ z = optimalQ M γ hM hγ0 hγ1 z ∧
      availableOptimalQ M γ hM hγ0 hγ1 Set.univ z =
        qValue M γ (optimalValue M γ hM hγ0 hγ1) z.1 z.2 := by
  have h := availableOptimalQ_eq_qValue_of_policyValue_eq hM hγ0 hγ1
    (greedy M γ (optimalValue M γ hM hγ0 hγ1)) (fun _ => Set.mem_univ _)
    (policyValue_greedy hM hγ0 hγ1) z
  exact ⟨h.trans (optimalQ_eq_qValue hM hγ0 hγ1 z.1 z.2).symm, h⟩

/-- **For a decision process with finitely many states and actions, stochastic transitions, rewards
in $[0, 1]$, a discount $0 \le \gamma < 1$ and a set $Z$ of available pairs, the optimal action
value over the deterministic stationary policies that use only pairs of $Z$ lies in
$[0, 1/(1 - \gamma)]$ at every pair, also when there is no such policy.**

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
§2. -/
theorem availableOptimalQ_mem_Icc [Finite A] (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (Z : Set (S × A)) (z : S × A) :
    availableOptimalQ M γ hM hγ0 hγ1 Z z ∈ Set.Icc 0 (1 / (1 - γ)) := by
  classical
  have := Fintype.ofFinite A
  have h1γ : 0 < 1 - γ := by linarith
  have : Nonempty S := ⟨z.1⟩
  have : Nonempty A := ⟨z.2⟩
  have hq : ∀ σ : S → A, qValue M γ (policyValue M γ hM hγ0 hγ1 σ) z.1 z.2 ∈
      Set.Icc 0 (1 / (1 - γ)) := fun σ => by
    have h := Simplex.stochQValue_mem hM hγ0 hγ1 (Simplex.StochasticPolicy.ofDet σ) z.1 z.2
    simp only [Simplex.stochQValue, Simplex.stochValue_ofDet] at h
    have hmin : 0 ≤ ⨅ s, ⨅ a, M.reward s a := le_ciInf fun s => le_ciInf fun a => (hr s a).1
    have hmax : (⨆ s, ⨆ a, M.reward s a) ≤ 1 := ciSup_le fun s => ciSup_le fun a => (hr s a).2
    exact ⟨(div_nonneg hmin h1γ.le).trans h.1,
      h.2.trans (div_le_div_of_nonneg_right hmax h1γ.le)⟩
  by_cases hne : Nonempty {σ : S → A // ∀ s, (s, σ s) ∈ Z}
  · exact ⟨le_ciSup_of_le (Finite.bddAbove_range fun τ : {τ : S → A // ∀ s, (s, τ s) ∈ Z} =>
      qValue M γ (policyValue M γ hM hγ0 hγ1 τ.1) z.1 z.2) hne.some (hq _).1,
      ciSup_le fun σ => (hq σ.1).2⟩
  · have := not_nonempty_iff.1 hne
    rw [availableOptimalQ, iSup_of_empty', Real.sSup_empty]
    exact ⟨le_rfl, by positivity⟩

/-- **For decision processes with finitely many states, stochastic transitions, real rewards, a
common discount $0 \le \gamma < 1$ and a common finite set of available pairs, finite measures $P_i$
and an estimate, $(\varepsilon, \delta)$-correctness implies $(\varepsilon', \delta')$-correctness
for all $\varepsilon \le \varepsilon'$ and $\delta \le \delta'$.**

Source: derived here. -/
theorem IsPACCorrect.mono {ι Ω : Type*} [MeasurableSpace Ω]
    {Ms : ι → MDP S A ℝ} {hMs : ∀ i, (Ms i).Stochastic} {Z : Finset (S × A)}
    {P : ι → Measure Ω} [∀ i, IsFiniteMeasure (P i)] {Q : Ω → S × A → ℝ} {ε ε' δ δ' : ℝ}
    (h : IsPACCorrect Ms hMs γ hγ0 hγ1 Z P Q ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsPACCorrect Ms hMs γ hγ0 hγ1 Z P Q ε' δ' := fun i =>
  (by linarith : 1 - δ' ≤ 1 - δ).trans <| (h i).trans <|
    measureReal_mono (fun _ hω z hz => (hω z hz).trans hε)

/-- **For decision processes with finitely many states, stochastic transitions, real rewards, a
common discount $0 \le \gamma < 1$, a common finite set of available pairs and measures $P_i$, every
estimate is $(\varepsilon, \delta)$-correct for every accuracy $\varepsilon$ and every
$\delta \ge 1$.**

Source: derived here. -/
theorem isPACCorrect_of_one_le {ι Ω : Type*} [MeasurableSpace Ω]
    (Ms : ι → MDP S A ℝ) (hMs : ∀ i, (Ms i).Stochastic) (Z : Finset (S × A))
    (P : ι → Measure Ω) (Q : Ω → S × A → ℝ) (ε : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    IsPACCorrect Ms hMs γ hγ0 hγ1 Z P Q ε δ := fun _ =>
  (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg

end CSLibExt.Algorithms.Lean.MDP.PACCorrectness
