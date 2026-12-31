/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SampleComplexityOfExploration
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Total reward of a run in an MDP with random rewards

A learning algorithm acts forever in a finite MDP with reward distributions: after the history
$(s_0, a_0, r_0, \dots, s_t)$ it draws an action $a_t$, receives a reward $r_t$ drawn from the
reward distribution of $(s_t, a_t)$ and moves to $s_{t+1}$ drawn from the transition probabilities.
The law of the run is `RewardMDP.runMeasure`. The module adds the quantities of the regret: the
history of the first $t$ steps as a history of UCRL2 and its law, the total reward
$R(T) = r_0 + \dots + r_{T-1}$ and its expectation.

* `runPrefix`, `prefixLaw`: the first $t$ steps and their law; `toHistory`: the conversion of a
  history of a run into a history of UCRL2.
* `totalReward`, `expectedTotalReward`: $R(T)$ and $\mathbb{E}[R(T)]$.
* `integral_rewardAt`, `expectedTotalReward_succ`: $\mathbb{E}[r_t] = \mathbb{E}[\bar r(s_t, a_t)]$,
  so each step adds the expected mean reward of its state and action.

The pair (first $t$ steps, point at time $t + 1$) has the law of the first $t$ steps composed with
the step kernel
(`ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure`); after every
history, the mean reward under the step kernel is the mean of $\bar r$ at the action drawn.

## References

* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010), 1563–1600, Section 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Preorder
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

section Measurable

variable {S B : Type u} [MeasurableSpace S] [MeasurableSpace B]

/-- **Measurable structure on histories.** For measurable spaces $S$ and $B$, the histories
$(s_0, b_0, s_1, \dots, b_{t-1}, s_t)$ of $t$ steps carry the product structure of
$S \times (B \times S)^t$, built step by step.

Source: introduced here as notation. -/
noncomputable instance History.instMeasurableSpace : (t : ℕ) → MeasurableSpace (History S B t)
  | 0 => ‹MeasurableSpace S›
  | t + 1 => @Prod.instMeasurableSpace _ _ (History.instMeasurableSpace t) Prod.instMeasurableSpace

/-- **Points of histories are measurable: for measurable spaces $S$ and $B$ with measurable
points and every $t$, every point of the histories of $t$ steps is measurable.**

Source: derived here. -/
instance History.instMeasurableSingletonClass [MeasurableSingletonClass S]
    [MeasurableSingletonClass B] : (t : ℕ) → MeasurableSingletonClass (History S B t)
  | 0 => ‹_›
  | t + 1 => by
    have := History.instMeasurableSingletonClass t
    exact Prod.instMeasurableSingletonClass

/-- **For measurable spaces $S$ and $B$ and every $t$, the last state of a history of $t$ steps is a
measurable function of the history.**

Source: derived here. -/
theorem History.measurable_last : (t : ℕ) → Measurable (History.last (S := S) (A := B) t)
  | 0 => measurable_id
  | _ + 1 => measurable_snd.comp measurable_snd

end Measurable

namespace RandomReward

section Run

variable {S A : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

/-- **The first $t$ steps of a run as a history**:
$(s_0, (a_0, r_0), s_1, \dots, (a_{t-1}, r_{t-1}), s_t)$, the histories of UCRL2 with an action and
a reward at each step.

Source: introduced here as notation. -/
def runPrefix : (t : ℕ) → (Π n, RunPoint S A n) → History S (A × ℝ) t
  | 0, ω => ω 0
  | t + 1, ω => (runPrefix t ω, (((ω (t + 1)).1, (ω (t + 1)).2.1), (ω (t + 1)).2.2))

omit [Fintype S] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable A] in
/-- **For measurable spaces of states and actions and every $t$, the first $t$ steps of a run, as a
history, are a measurable function of the run.**

Source: derived here. -/
theorem measurable_runPrefix : (t : ℕ) → Measurable (runPrefix (S := S) (A := A) t)
  | 0 => measurable_pi_apply 0
  | t + 1 => by
    have h := measurable_pi_apply (X := RunPoint S A) (t + 1)
    exact (measurable_runPrefix t).prodMk (((measurable_fst.comp h).prodMk
      (measurable_fst.comp (measurable_snd.comp h))).prodMk
        (measurable_snd.comp (measurable_snd.comp h)))

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Countable A] in
/-- **For every $t$ and every run, the last state of the history of its first $t$ steps is the
state at time $t$.**

Source: derived here. -/
theorem last_runPrefix : (t : ℕ) → (ω : Π n, RunPoint S A n) →
    History.last t (runPrefix t ω) = RunPoint.state t (ω t)
  | 0, _ => (RunPoint.state_zero _).symm
  | t + 1, ω => (RunPoint.state_succ t (ω (t + 1))).symm

/-- **Law of the first $t$ steps of the run.** For a finite set of states and a countable set of
actions, both with measurable points, a finite MDP with reward distributions, a learning algorithm
and a start state $s_0$, the law of the history of the first $t$ steps of the run.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 1, in substance. -/
noncomputable def prefixLaw (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) (t : ℕ) :
    Measure (History S (A × ℝ) t) :=
  (M.runMeasure ρ s₀).map (runPrefix t)

/-- **For a finite set of states and a countable set of actions, both with measurable points, a
finite MDP with reward distributions (transition probabilities and, at every pair $(s, a)$, a reward
law on $[0, 1]$ with mean $\bar r(s, a)$), a learning algorithm (a law of the action at every time
given the history) and a start state $s_0$ and every $t$, the law of the first $t$ steps of the run
is a probability measure.**

Source: derived here. -/
instance isProbabilityMeasure_prefixLaw (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A)
    (s₀ : S) (t : ℕ) : IsProbabilityMeasure (prefixLaw M ρ s₀ t) := by
  unfold prefixLaw
  infer_instance

/-- **The action taken at time $t$ on a run**, the action of the point at time $t + 1$.

Source: introduced here as notation. -/
def actionAt (t : ℕ) (ω : Π n, RunPoint S A n) : A :=
  (ω (t + 1)).1

omit [Fintype S] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable A] in
/-- **For measurable spaces of states and actions and every $t$, the action at time $t$ is a
measurable function of the run.**

Source: derived here. -/
theorem measurable_actionAt (t : ℕ) : Measurable (actionAt (S := S) (A := A) t) :=
  measurable_fst.comp (measurable_pi_apply (X := RunPoint S A) (t + 1))

/-- **Total reward** $R(T) = r_0 + \dots + r_{T-1}$ of the first $T$ steps of a run, with
$R(0) = 0$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 1, in substance. -/
noncomputable def totalReward (T : ℕ) (ω : Π n, RunPoint S A n) : ℝ :=
  ∑ t ∈ range T, RunPoint.rewardAt t ω

omit [Fintype S] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable A] in
/-- **For measurable spaces of states and actions and every $T$, the total reward $R(T)$ is a
measurable function of the run.**

Source: derived here. -/
theorem measurable_totalReward (T : ℕ) : Measurable (totalReward (S := S) (A := A) T) :=
  Finset.measurable_sum _ fun t _ ↦ RunPoint.measurable_rewardAt t

/-- **For a finite set of states and a countable set of actions, both with measurable points, a
finite MDP with reward distributions (transition probabilities and, at every pair $(s, a)$, a reward
law on $[0, 1]$ with mean $\bar r(s, a)$), a learning algorithm (a law of the action at every time
given the history) and a start state $s_0$ and every $T$, the total reward
$R(T) = r_0 + \dots + r_{T-1}$ lies in $[0, T]$ almost surely under the law of the run.**

Source: derived here. -/
theorem ae_totalReward_mem_Icc (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S)
    (T : ℕ) : ∀ᵐ ω ∂M.runMeasure ρ s₀, totalReward T ω ∈ Set.Icc (0 : ℝ) T := by
  rw [M.runMeasure_eq_traj ρ s₀]
  have h : ∀ᵐ ω ∂Kernel.traj (M.stepKernel ρ) 0 ((MeasurableEquiv.piUnique _).symm s₀),
      ∀ t : ℕ, RunPoint.rewardAt t ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun t ↦ M.ae_rewardAt_mem_Icc ρ (Nat.zero_le t) _
  filter_upwards [h] with ω hω
  constructor
  · exact Finset.sum_nonneg fun t _ ↦ (hω t).1
  · calc totalReward T ω ≤ ∑ _t ∈ range T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ (hω t).2
      _ = T := by simp

/-- **For a finite set of states and a countable set of actions, both with measurable points, a
finite MDP with reward distributions (transition probabilities and, at every pair $(s, a)$, a reward
law on $[0, 1]$ with mean $\bar r(s, a)$), a learning algorithm (a law of the action at every time
given the history) and a start state $s_0$ and every $T$, the total reward $R(T)$ is integrable
under the law of the run.**

Source: derived here. -/
theorem integrable_totalReward (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S)
    (T : ℕ) : Integrable (totalReward T) (M.runMeasure ρ s₀) :=
  Integrable.of_mem_Icc 0 T (measurable_totalReward T).aemeasurable
    (ae_totalReward_mem_Icc M ρ s₀ T)

/-- **Expected total reward.** For a finite set of states and a countable set of actions, both with
measurable points, a finite MDP with reward distributions, a learning algorithm, a start state $s_0$
and $T$ steps, $\mathbb{E}[R(T)]$ is the Bochner integral of the total reward under the law of the
run. It would be $0$ for a non-integrable function; here the total reward is integrable.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 1, in substance. -/
noncomputable def expectedTotalReward (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S)
    (T : ℕ) : ℝ :=
  ∫ ω, totalReward T ω ∂M.runMeasure ρ s₀

-- after a history, the mean reward of the next step is the mean of `R` at the action drawn
private theorem integral_stepKernel_reward (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A)
    (t : ℕ) (y : Π i : Iic t, RunPoint S A i) :
    ∫ z, z.2.1 ∂M.stepKernel ρ t y =
      ∫ z, M.reward (RunPoint.lastState t y) z.1 ∂M.stepKernel ρ t y := by
  have hint : Integrable (fun z : A × ℝ × S ↦ z.2.1) (M.stepKernel ρ t y) := by
    refine Integrable.of_mem_Icc 0 1 (measurable_fst.comp measurable_snd).aemeasurable ?_
    rw [ae_iff]
    simpa using M.stepKernel_reward_not_mem_Icc ρ t y
  have hint' : Integrable (fun z : A × ℝ × S ↦ M.reward (RunPoint.lastState t y) z.1)
      (M.stepKernel ρ t y) :=
    Integrable.of_bound ((measurable_of_countable _).comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        have h := M.reward_mem_Icc (RunPoint.lastState t y) z.1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h.1, h.2])
  rw [M.stepKernel_def ρ t] at hint hint' ⊢
  rw [ProbabilityTheory.integral_compProd hint, ProbabilityTheory.integral_compProd hint']
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  simp only [Kernel.comap_apply]
  rw [M.integral_fst_outcomeKernel, integral_const, probReal_univ, one_smul]

/-- **Expected reward of a step. For a finite set of states and a countable set of actions, both
with measurable points, a finite MDP with reward distributions (transition probabilities and, at
every pair $(s, a)$, a reward law on $[0, 1]$ with mean $\bar r(s, a)$), a learning algorithm (a law
of the action at every time given the history) and a start state $s_0$ and every $t$, the expected
reward at time $t$ is the expected mean reward of the state and the action at time $t$:
$\mathbb{E}[r_t] = \mathbb{E}\big[\bar r(s_t, a_t)\big]$.**

Source: derived here. -/
theorem integral_rewardAt (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) (t : ℕ) :
    ∫ ω, RunPoint.rewardAt t ω ∂M.runMeasure ρ s₀ =
      ∫ ω, M.reward (RunPoint.state t (ω t)) (actionAt t ω) ∂M.runMeasure ρ s₀ := by
  have hj := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := Measure.dirac s₀) (κ := M.stepKernel ρ) (a := t)
  rw [← M.runMeasure_def ρ s₀] at hj
  have hg : Measurable fun ω : Π n, RunPoint S A n ↦ (frestrictLe t ω, ω (t + 1)) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have hF₁ : Measurable fun p : (Π i : Iic t, RunPoint S A i) × RunPoint S A (t + 1) ↦ p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hR : Measurable fun q : S × A ↦ M.reward q.1 q.2 := measurable_of_countable _
  have hF₂ : Measurable fun p : (Π i : Iic t, RunPoint S A i) × RunPoint S A (t + 1) ↦
      M.reward (RunPoint.lastState t p.1) p.2.1 :=
    hR.comp (((RunPoint.measurable_lastState t).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  have hrew : Integrable (RunPoint.rewardAt t) (M.runMeasure ρ s₀) := by
    rw [M.runMeasure_eq_traj ρ s₀]
    exact M.integrable_rewardAt ρ (Nat.zero_le t) _
  have hint₁ : Integrable (fun p : (Π i : Iic t, RunPoint S A i) × RunPoint S A (t + 1) ↦ p.2.2.1)
      ((M.runMeasure ρ s₀).map (frestrictLe t) ⊗ₘ M.stepKernel ρ t) := by
    rw [hj, integrable_map_measure hF₁.aestronglyMeasurable hg.aemeasurable]
    have e : ((fun p : (Π i : Iic t, RunPoint S A i) × RunPoint S A (t + 1) ↦ p.2.2.1) ∘
        fun ω : Π n, RunPoint S A n ↦ (frestrictLe t ω, ω (t + 1))) = RunPoint.rewardAt t :=
      funext fun ω ↦ (RunPoint.rewardAt_def t ω).symm
    rw [e]
    exact hrew
  have hint₂ : Integrable (fun p : (Π i : Iic t, RunPoint S A i) × RunPoint S A (t + 1) ↦
      M.reward (RunPoint.lastState t p.1) p.2.1)
      ((M.runMeasure ρ s₀).map (frestrictLe t) ⊗ₘ M.stepKernel ρ t) :=
    Integrable.of_bound hF₂.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      have h := M.reward_mem_Icc (RunPoint.lastState t p.1) p.2.1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h.1, h.2])
  have h₁ : ∫ ω, RunPoint.rewardAt t ω ∂M.runMeasure ρ s₀ =
      ∫ p, p.2.2.1 ∂((M.runMeasure ρ s₀).map (frestrictLe t) ⊗ₘ M.stepKernel ρ t) := by
    rw [hj, integral_map hg.aemeasurable hF₁.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ RunPoint.rewardAt_def t ω)
  have h₂ : ∫ ω, M.reward (RunPoint.state t (ω t)) (actionAt t ω) ∂M.runMeasure ρ s₀ =
      ∫ p, M.reward (RunPoint.lastState t p.1) p.2.1
        ∂((M.runMeasure ρ s₀).map (frestrictLe t) ⊗ₘ M.stepKernel ρ t) := by
    rw [hj, integral_map hg.aemeasurable hF₂.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [RunPoint.lastState_def, frestrictLe_apply, actionAt])
  rw [h₁, h₂, Measure.integral_compProd hint₁, Measure.integral_compProd hint₂]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ integral_stepKernel_reward M ρ t y)

/-- **Each step adds the expected mean reward of its state and action. For a finite set of states
and a countable set of actions, both with measurable points, a finite MDP with reward distributions
(transition probabilities and, at every pair $(s, a)$, a reward law on $[0, 1]$ with mean
$\bar r(s, a)$), a learning algorithm (a law of the action at every time given the history) and a
start state $s_0$ and every $T$, with $R(T) = r_0 + \dots + r_{T-1}$:
$\mathbb{E}[R(T + 1)] = \mathbb{E}[R(T)] + \mathbb{E}\big[\bar r(s_T, a_T)\big]$.**

Source: derived here. -/
theorem expectedTotalReward_succ (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S)
    (T : ℕ) : expectedTotalReward M ρ s₀ (T + 1) = expectedTotalReward M ρ s₀ T +
      ∫ ω, M.reward (RunPoint.state T (ω T)) (actionAt T ω) ∂M.runMeasure ρ s₀ := by
  have hT : Integrable (RunPoint.rewardAt T) (M.runMeasure ρ s₀) := by
    rw [M.runMeasure_eq_traj ρ s₀]
    exact M.integrable_rewardAt ρ (Nat.zero_le T) _
  have e : (fun ω : Π n, RunPoint S A n ↦ totalReward (T + 1) ω) =
      fun ω ↦ totalReward T ω + RunPoint.rewardAt T ω :=
    funext fun ω ↦ by simp only [totalReward, sum_range_succ]
  simp only [expectedTotalReward]
  rw [e, integral_add (integrable_totalReward M ρ s₀ T) hT, integral_rewardAt]

end Run

section Histories

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]

/-- **A history of a run as a history of UCRL2**: $(s_0, (a_0, r_0, s_1), \dots)$ read as
$(s_0, ((a_0, r_0), s_1), \dots)$.

Source: introduced here as notation. -/
def toHistory : (t : ℕ) → (Π i : Iic t, RunPoint S A i) → History S (A × ℝ) t
  | 0, y => y ⟨0, mem_Iic.2 le_rfl⟩
  | t + 1, y => (toHistory t (frestrictLe₂ (Nat.le_succ t) y),
      (((y ⟨t + 1, mem_Iic.2 le_rfl⟩).1, (y ⟨t + 1, mem_Iic.2 le_rfl⟩).2.1),
        (y ⟨t + 1, mem_Iic.2 le_rfl⟩).2.2))

/-- **For measurable spaces of states and actions and every $t$, the conversion of a history of a
run up to time $t$ into a history of UCRL2 is measurable.**

Source: derived here. -/
theorem measurable_toHistory : (t : ℕ) → Measurable (toHistory (S := S) (A := A) t)
  | 0 => measurable_pi_apply _
  | t + 1 => by
    have h := measurable_pi_apply (X := fun i : Iic (t + 1) ↦ RunPoint S A i)
      ⟨t + 1, mem_Iic.2 le_rfl⟩
    exact ((measurable_toHistory t).comp (measurable_frestrictLe₂ _)).prodMk
      (((measurable_fst.comp h).prodMk (measurable_fst.comp (measurable_snd.comp h))).prodMk
        (measurable_snd.comp (measurable_snd.comp h)))

omit [MeasurableSpace S] [MeasurableSpace A] in
/-- **For every $t$ and every run, the history of its first $t$ steps is the conversion of its
restriction to the times $0, \dots, t$ into a history of UCRL2.**

Source: derived here. -/
theorem runPrefix_eq_toHistory : (t : ℕ) → (ω : Π n, RunPoint S A n) →
    runPrefix t ω = toHistory t (frestrictLe t ω)
  | 0, _ => rfl
  | t + 1, ω => by
    simp only [runPrefix, toHistory]
    rw [runPrefix_eq_toHistory t ω]
    rfl

omit [MeasurableSpace S] [MeasurableSpace A] in
/-- **For every $t$ and every history of a run up to time $t$, its conversion into a history of
UCRL2 has the same last state.**

Source: derived here. -/
theorem last_toHistory : (t : ℕ) → (y : Π i : Iic t, RunPoint S A i) →
    History.last t (toHistory t y) = RunPoint.lastState t y
  | 0, y => by rw [RunPoint.lastState_def, RunPoint.state_zero]; rfl
  | t + 1, y => by rw [RunPoint.lastState_def, RunPoint.state_succ]; rfl

end Histories

end RandomReward

end Cslib.Algorithms.Lean.MarkovDecision
