/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MonotonicValuePropagation.Algorithm
public import CSLibExt.MachineLearning.DecisionMaking.StructuredObservations
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The run of modified Monotonic Value Propagation

How does modified Monotonic Value Propagation interact with an episodic MDP? In each episode it
plays the policy computed from the earlier episodes, and the environment draws the episode under
that policy.

* `Environment`: transition laws $P_{s,a,h}$, laws $R_{s,a,h}$ of the immediate reward on $[0, H]$
  and a law $\mu$ of the initial state; `Environment.HasBoundedReturns`: every return lies in
  $[0, H]$ almost surely.
* `outcomeLaw`, `outcomeKernel`, `Episode.update`, `stepKernel`, `partialLaw` and `episodeLaw`: the
  law of an episode under a deterministic Markov policy, built step by step.
* `model`: the interaction model of `CSLibExt.MachineLearning.DecisionMaking.StructuredObservations`
  whose decisions are the policies, whose observations are the episodes and whose rewards are the
  returns.
* `dataOf`, `decision`, `measurable_decision` and `learner`: the algorithm as a learner that plays
  with probability one the policy computed from the episodes of the history.
* `runLaw`: the law of the history of $K$ episodes.

## Conventions

* The episode drawn under a policy $\pi$ starts in $s_0 \sim \mu$; at step $h$ the action is
  $a_h = \pi_h(s_h)$, and $(r_h, s_{h+1})$ is drawn from $R_{s_h,a_h,h} \otimes P_{s_h,a_h,h}$
  given the earlier entries. Each episode is drawn given the history, so its initial state is
  independent of the earlier episodes.
* The source's assumption that every trajectory has a total reward in $[0, H]$ is the separate
  condition `Environment.HasBoundedReturns`, for the policies the algorithm can play.

## References

* [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
  Reinforcement Learning* (Section 2, Assumption 1, Section 3, Algorithm 1)][zhang2023settling],
  arXiv:2307.13586v4.
* [D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive Decision
  Making* (Section 7.1)][foster2026foundationsv2], arXiv:2312.16730v2.
-/

@[expose] public section

namespace Cslib.MachineLearning.MonotonicValuePropagation

open MeasureTheory ProbabilityTheory Finset

variable {S A H : ℕ}

/-- **The environment of modified Monotonic Value Propagation: an episodic MDP with $S$ states, $A$
actions and horizon $H$, given by transition laws $P_{s,a,h}$ on the states, laws $R_{s,a,h}$ of
the immediate reward on $[0, H]$, both functions of the step $h$, and a law $\mu$ of the initial
state.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 2, Assumption 1)][zhang2023settling]. -/
structure Environment (S A H : ℕ) where
  /-- The transition law $P_{s,a,h}$ of the next state. -/
  trans : Fin H → Fin S → Fin A → PMF (Fin S)
  /-- The law $R_{s,a,h}$ of the immediate reward. -/
  reward : Fin H → Fin S → Fin A → Measure ℝ
  /-- Every reward law is a probability measure. -/
  isProbabilityMeasure_reward : ∀ h s a, IsProbabilityMeasure (reward h s a)
  /-- Every immediate reward lies in $[0, H]$ almost surely. -/
  ae_reward_mem_Icc : ∀ h s a, ∀ᵐ r ∂reward h s a, r ∈ Set.Icc (0 : ℝ) H
  /-- The law $\mu$ of the initial state. -/
  init : PMF (Fin S)

attribute [instance] Environment.isProbabilityMeasure_reward

/-- **The law of the outcome of a step: for an environment, a step $h$, a state $s$ and an action
$a$, the product law $R_{s,a,h} \otimes P_{s,a,h}$ of the immediate reward and the next state.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 2)][zhang2023settling]. -/
noncomputable def outcomeLaw (env : Environment S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    Measure (ℝ × Fin S) :=
  (env.reward h s a).prod (env.trans h s a).toMeasure

/-- **The law of the outcome of a step is a probability law: for an environment, a step $h$, a state
$s$ and an action $a$, $R_{s,a,h} \otimes P_{s,a,h}$ has total mass $1$.**

Source: derived here. -/
instance isProbabilityMeasure_outcomeLaw (env : Environment S A H) (h : Fin H) (s : Fin S)
    (a : Fin A) : IsProbabilityMeasure (outcomeLaw env h s a) := by
  unfold outcomeLaw
  infer_instance

/-- **An episode completed at one step: the episode $e$ with the action $a$ and the reward $r$ at
step $j$ and the state $s'$ at step $j + 1$, the other entries unchanged.**

Source: introduced here as notation. -/
def Episode.update (e : Episode S A H) (j : Fin H) (a : Fin A) (r : ℝ) (s' : Fin S) :
    Episode S A H :=
  (Function.update e.1 j.succ s', Function.update e.2.1 j a, Function.update e.2.2 j r)

/-- **Completing an episode at a step with the action of a policy is measurable: for a
deterministic Markov policy $\pi$ and a step $j$, the map that sends an episode $e$ and an outcome
$(r, s')$ to $e$ completed at step $j$ with the action $\pi_j(s_j)$, the reward $r$ and the next
state $s'$, where $s_j$ is the state of $e$ at step $j$, is measurable.**

Source: derived here. -/
theorem measurable_update_policy (π : Fin H → Fin S → Fin A) (j : Fin H) :
    Measurable fun p : Episode S A H × (ℝ × Fin S) ↦
      p.1.update j (π j (p.1.1 j.castSucc)) p.2.1 p.2.2 := by
  have hs : Measurable fun p : Episode S A H × (ℝ × Fin S) ↦ p.1.1 j.castSucc :=
    measurable_fst.fst.eval
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i = j.succ
    · subst hi
      simp only [Function.update_self]
      exact measurable_snd.snd
    · simp only [Function.update_of_ne hi]
      exact measurable_fst.fst.eval
  · refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact (measurable_of_countable (π i)).comp hs
    · simp only [Function.update_of_ne hi]
      exact measurable_fst.snd.fst.eval
  · refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact measurable_snd.fst
    · simp only [Function.update_of_ne hi]
      exact measurable_fst.snd.snd.eval

/-- **The kernel of the outcome of a step under a policy: for an environment, a deterministic
Markov policy $\pi$ and a step $j$, the kernel that gives each state $s$ the law
$R_{s,\pi_j(s),j} \otimes P_{s,\pi_j(s),j}$ of the reward and the next state.**

Source: introduced here as notation. -/
noncomputable def outcomeKernel (env : Environment S A H) (π : Fin H → Fin S → Fin A)
    (j : Fin H) : Kernel (Fin S) (ℝ × Fin S) :=
  Kernel.ofFunOfCountable fun s ↦ outcomeLaw env j s (π j s)

/-- **The kernel of the outcome of a step is a Markov kernel: for an environment, a deterministic
Markov policy and a step, each law of the kernel of the outcome is a probability law.**

Source: derived here. -/
instance isMarkovKernel_outcomeKernel (env : Environment S A H) (π : Fin H → Fin S → Fin A)
    (j : Fin H) : IsMarkovKernel (outcomeKernel env π j) :=
  ⟨fun s ↦ by change IsProbabilityMeasure (outcomeLaw env j s (π j s)); infer_instance⟩

/-- **The kernel of a step of an episode under a policy: for an environment, a deterministic Markov
policy $\pi$ and a step $j$, the kernel that completes an episode at step $j$: with $s$ its state
at step $j$, the action is $\pi_j(s)$, and the reward and the state at step $j + 1$ are drawn
from $R_{s,\pi_j(s),j} \otimes P_{s,\pi_j(s),j}$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 2)][zhang2023settling]. -/
noncomputable def stepKernel (env : Environment S A H) (π : Fin H → Fin S → Fin A) (j : Fin H) :
    Kernel (Episode S A H) (Episode S A H) :=
  (Kernel.deterministic id measurable_id ×ₖ
      (outcomeKernel env π j).comap (fun e : Episode S A H ↦ e.1 j.castSucc)
        ((measurable_pi_apply _).comp measurable_fst)).map
    fun p ↦ p.1.update j (π j (p.1.1 j.castSucc)) p.2.1 p.2.2

/-- **The kernel of a step of an episode is a Markov kernel: for an environment, a deterministic
Markov policy and a step, each law of the kernel of the step is a probability law.**

Source: derived here. -/
instance isMarkovKernel_stepKernel (env : Environment S A H) (π : Fin H → Fin S → Fin A)
    (j : Fin H) : IsMarkovKernel (stepKernel env π j) := by
  unfold stepKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_update_policy π j)

variable [NeZero A]

/-- **The law of the first steps of an episode under a policy: for an environment and a
deterministic Markov policy $\pi$, the law of the episode after $j$ steps, the initial state drawn
from $\mu$ and each step completed by the kernel of that step; the entries of the steps not yet
taken are $0$.** After $H$ steps it is the law of the whole episode.

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 2)][zhang2023settling]. -/
noncomputable def partialLaw (env : Environment S A H) (π : Fin H → Fin S → Fin A) :
    ℕ → Measure (Episode S A H)
  | 0 => env.init.toMeasure.map fun s ↦ (fun _ ↦ s, fun _ ↦ 0, fun _ ↦ 0)
  | j + 1 => if hj : j < H then (partialLaw env π j).bind (stepKernel env π ⟨j, hj⟩)
      else partialLaw env π j

/-- **The law of an episode under a policy: for an environment with horizon $H$ and a deterministic
Markov policy $\pi$, the law of $(s_0, a_0, r_0, s_1, \dots, s_H)$ with $s_0$ drawn from $\mu$,
$a_h = \pi_h(s_h)$ and $(r_h, s_{h+1})$ drawn from $R_{s_h,a_h,h} \otimes P_{s_h,a_h,h}$ given the
earlier entries.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 2)][zhang2023settling]. -/
noncomputable def episodeLaw (env : Environment S A H) (π : Fin H → Fin S → Fin A) :
    Measure (Episode S A H) :=
  partialLaw env π H

/-- **Every partial law of an episode is a probability measure: for an environment with $A \ge 1$
actions, a deterministic Markov policy and a number $j$ of steps, the law of the episode after $j$
steps has total mass $1$.**

Source: derived here. -/
theorem isProbabilityMeasure_partialLaw (env : Environment S A H)
    (π : Fin H → Fin S → Fin A) : ∀ j, IsProbabilityMeasure (partialLaw env π j)
  | 0 => by
    rw [partialLaw]
    infer_instance
  | j + 1 => by
    have := isProbabilityMeasure_partialLaw env π j
    rw [partialLaw]
    split_ifs with hj
    · refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ (Kernel.measurable _).aemeasurable]
      simp
    · exact this

/-- **The law of an episode is a probability law: for an environment and a deterministic Markov
policy, the law of an episode under the policy has total mass $1$.**

Source: derived here. -/
instance isProbabilityMeasure_episodeLaw (env : Environment S A H)
    (π : Fin H → Fin S → Fin A) : IsProbabilityMeasure (episodeLaw env π) :=
  isProbabilityMeasure_partialLaw env π H

/-- **Bounded returns: under every deterministic Markov policy, the total reward
$r_0 + \dots + r_{H-1}$ of the episode lies in $[0, H]$ almost surely.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 2, Assumption 1)][zhang2023settling], for deterministic Markov
policies. -/
def Environment.HasBoundedReturns (env : Environment S A H) : Prop :=
  ∀ π : Fin H → Fin S → Fin A, ∀ᵐ e ∂episodeLaw env π, ∑ h, e.reward h ∈ Set.Icc (0 : ℝ) H

/-- **The interaction model of an environment: the decisions are the deterministic Markov
policies, and a policy $\pi$ yields an episode drawn from the law of an episode under $\pi$, with
its return $r_0 + \dots + r_{H-1}$ as the reward of the round.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 2)][zhang2023settling]; the interaction is the one of
[D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive Decision
Making* (Section 7.1)][foster2026foundationsv2]. -/
noncomputable def model (env : Environment S A H) :
    DecisionMaking.Model (Fin H → Fin S → Fin A) (Episode S A H) where
  kernel := Kernel.ofFunOfCountable fun π ↦ (episodeLaw env π).map fun e ↦ (∑ h, e.2.2 h, e)
  isMarkovKernel_kernel := ⟨fun π ↦ by
    change IsProbabilityMeasure ((episodeLaw env π).map fun e ↦ (∑ h, e.2.2 h, e))
    infer_instance⟩

variable [NeZero S]

/-- **The episodes of a history of $t$ rounds: the episode observed in round $k' < t$, and a fixed
episode for $k' \ge t$.**

Source: introduced here as notation. -/
def dataOf {t : ℕ} (hist : DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) t) :
    ℕ → Episode S A H :=
  fun k' ↦ if hk : k' < t then (hist ⟨k', hk⟩).2.2 else default

/-- **The decision of modified Monotonic Value Propagation after a history of $t$ rounds: the policy
$\pi^t$ of the algorithm computed from the episodes of the history, for $K$ episodes and a
confidence $\delta$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def decision (K : ℕ) (δ : ℝ) (t : ℕ)
    (hist : DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) t) :
    Fin H → Fin S → Fin A :=
  fun h s ↦ policy K δ (dataOf hist) t h s

-- The episodes with given states and actions and the rewards `ρ`, for the rounds before `t`.
private def build {t : ℕ} (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A))
    (ρ : Fin t → Fin H → ℝ) : ℕ → Episode S A H :=
  fun k' ↦ if hk : k' < t then ((σ ⟨k', hk⟩).1, (σ ⟨k', hk⟩).2, ρ ⟨k', hk⟩) else default

-- The states of the built episodes do not depend on the rewards.
private theorem build_state {t : ℕ} (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A))
    (ρ ρ' : Fin t → Fin H → ℝ) (k' : ℕ) :
    (build σ ρ k').state = (build σ ρ' k').state := by
  unfold build Episode.state
  split_ifs <;> rfl

-- The actions of the built episodes do not depend on the rewards.
private theorem build_action {t : ℕ} (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A))
    (ρ ρ' : Fin t → Fin H → ℝ) (k' : ℕ) :
    (build σ ρ k').action = (build σ ρ' k').action := by
  unfold build Episode.action
  split_ifs <;> rfl

-- The visit counts of the built episodes do not depend on the rewards.
private theorem visitCount_build {t : ℕ} (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A))
    (ρ : Fin t → Fin H → ℝ) (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) :
    visitCount (build σ ρ) k h s a = visitCount (build σ 0) k h s a := by
  unfold visitCount
  congr 1
  ext x
  simp only [mem_filter, build_state σ ρ 0, build_action σ ρ 0]

-- The latest batches of the built episodes do not depend on the rewards.
private theorem latestBatch_build {t : ℕ} (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A))
    (ρ : Fin t → Fin H → ℝ) (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) :
    latestBatch (build σ ρ) k h s a = latestBatch (build σ 0) k h s a := by
  unfold latestBatch
  ext x
  simp only [mem_filter, visitCount_build σ ρ, build_state σ ρ 0, build_action σ ρ 0]

-- The transition estimates of the built episodes do not depend on the rewards.
private theorem transitionEstimate_build {t : ℕ}
    (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) (ρ : Fin t → Fin H → ℝ) (k : ℕ)
    (h : Fin H) (s : Fin S) (a : Fin A) (s' : Fin S) :
    transitionEstimate (build σ ρ) k h s a s' = transitionEstimate (build σ 0) k h s a s' := by
  have hf : ((latestBatch (build σ 0) k h s a).filter fun k' ↦ (build σ ρ k').state h.succ = s') =
      (latestBatch (build σ 0) k h s a).filter fun k' ↦ (build σ 0 k').state h.succ = s' := by
    ext x
    simp only [mem_filter, build_state σ ρ 0]
  unfold transitionEstimate
  rw [latestBatch_build σ ρ, hf]

-- The reward of a built episode is measurable in the rewards.
private theorem measurable_build_reward {t : ℕ}
    (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) (k' : ℕ) (h : Fin H) :
    Measurable fun ρ : Fin t → Fin H → ℝ ↦ (build σ ρ k').reward h := by
  by_cases hk : k' < t
  · simp only [build, hk, dite_true, Episode.reward]
    exact (measurable_pi_apply _).eval
  · simp only [build, hk, dite_false]
    exact measurable_const

-- The optimistic backup of the built episodes is measurable in the rewards.
private theorem measurable_backup_build {t : ℕ} (K : ℕ) (δ : ℝ)
    (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) (k : ℕ) (h : Fin H)
    {v : (Fin t → Fin H → ℝ) → Fin S → ℝ} (hv : ∀ s', Measurable fun ρ ↦ v ρ s') (s : Fin S)
    (a : Fin A) : Measurable fun ρ ↦ backup K δ (build σ ρ) k h (v ρ) s a := by
  have hB : ∀ ρ, latestBatch (build σ ρ) k h s a = latestBatch (build σ 0) k h s a :=
    fun ρ ↦ latestBatch_build σ ρ k h s a
  have hP : ∀ ρ s', transitionEstimate (build σ ρ) k h s a s' =
      transitionEstimate (build σ 0) k h s a s' := fun ρ s' ↦
    transitionEstimate_build σ ρ k h s a s'
  have hN : ∀ ρ, batchCount (build σ ρ) k h s a = batchCount (build σ 0) k h s a := fun ρ ↦ by
    simp only [batchCount, hB ρ]
  have hr : Measurable fun ρ ↦ rewardEstimate (build σ ρ) k h s a := by
    simp only [rewardEstimate, hB]
    exact (Finset.measurable_sum _ fun k' _ ↦ measurable_build_reward σ k' h).div_const _
  have hm : Measurable fun ρ ↦ secondMomentEstimate (build σ ρ) k h s a := by
    simp only [secondMomentEstimate, hB]
    exact (Finset.measurable_sum _ fun k' _ ↦
      (measurable_build_reward σ k' h).pow_const 2).div_const _
  have hvar : Measurable fun ρ ↦ variance (transitionEstimate (build σ ρ) k h s a) (v ρ) := by
    simp only [variance, hP]
    exact (Finset.measurable_sum _ fun s' _ ↦ ((hv s').pow_const 2).const_mul _).sub
      ((Finset.measurable_sum _ fun s' _ ↦ (hv s').const_mul _).pow_const 2)
  have hb : Measurable fun ρ ↦ bonus K δ (build σ ρ) k h s a (v ρ) := by
    simp only [bonus, hN]
    refine ((((hvar.mul_const _).div_const _).sqrt.const_mul _).add
      (((((hm.sub (hr.pow_const 2)).mul_const _).div_const _).sqrt).const_mul _)).add
        measurable_const
  simp only [backup, hP]
  exact ((hr.add (Finset.measurable_sum _ fun s' _ ↦ (hv s').const_mul _)).add hb).min
    measurable_const

-- The optimistic values of the built episodes are measurable in the rewards.
private theorem measurable_valueToGo_build {t : ℕ} (K : ℕ) (δ : ℝ)
    (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) (k : ℕ) :
    ∀ j s, Measurable fun ρ ↦ valueToGo K δ (build σ ρ) k j s
  | 0, s => by
    simp only [valueToGo]
    exact measurable_const
  | j + 1, s => by
    by_cases hj : j < H
    · simp only [valueToGo, hj, dite_true]
      have hsup := Finset.measurable_sup' (univ_nonempty (α := Fin A))
        (f := fun a ρ ↦ backup K δ (build σ ρ) k ⟨H - (j + 1), by omega⟩
          (valueToGo K δ (build σ ρ) k j) s a)
        fun a _ ↦ measurable_backup_build K δ σ k ⟨H - (j + 1), by omega⟩
          (v := fun ρ ↦ valueToGo K δ (build σ ρ) k j) (measurable_valueToGo_build K δ σ k j) s a
      convert hsup using 1
      funext ρ
      rw [Finset.sup'_apply]
    · simp only [valueToGo, hj, dite_false]
      exact measurable_const

-- The policy of the built episodes is measurable in the rewards.
private theorem measurable_policy_build {t : ℕ} (K : ℕ) (δ : ℝ)
    (σ : Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) (k : ℕ) (h : Fin H) (s : Fin S) :
    Measurable fun ρ ↦ policy K δ (build σ ρ) k h s := by
  have hQ : ∀ a, Measurable fun ρ ↦ actionValue K δ (build σ ρ) k h s a := fun a ↦
    measurable_backup_build K δ σ k h (measurable_valueToGo_build K δ σ k _) s a
  have hM : ∀ b, MeasurableSet {ρ | ∀ a', actionValue K δ (build σ ρ) k h s a' ≤
      actionValue K δ (build σ ρ) k h s b} := fun b ↦ by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a' ↦ measurableSet_le (hQ a') (hQ b)
  refine measurable_to_countable' fun a ↦ ?_
  have hset : (fun ρ ↦ policy K δ (build σ ρ) k h s) ⁻¹' {a} =
      {ρ | ∀ a', actionValue K δ (build σ ρ) k h s a' ≤ actionValue K δ (build σ ρ) k h s a} ∩
        ⋂ b, {ρ | (∀ a', actionValue K δ (build σ ρ) k h s a' ≤
          actionValue K δ (build σ ρ) k h s b) → a ≤ b} := by
    ext ρ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, policy]
    constructor
    · rintro rfl
      refine ⟨(mem_filter.1 (min'_mem _ (nonempty_maximizers K δ _ k h s))).2, fun b hb ↦ ?_⟩
      exact min'_le _ _ (mem_filter.2 ⟨mem_univ b, hb⟩)
    · rintro ⟨ha, hle⟩
      exact le_antisymm (min'_le _ _ (mem_filter.2 ⟨mem_univ a, ha⟩))
        (le_min' _ _ _ fun b hb ↦ hle b (mem_filter.1 hb).2)
  rw [hset]
  exact (hM a).inter (MeasurableSet.iInter fun b ↦ (hM b).imp (MeasurableSet.const _))

-- The episodes of a history are the built episodes of its states, actions and rewards.
private theorem dataOf_eq_build {t : ℕ}
    (hist : DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) t) :
    dataOf hist =
      build (fun i ↦ ((hist i).2.2.1, (hist i).2.2.2.1)) (fun i ↦ (hist i).2.2.2.2) := by
  funext k'
  unfold dataOf build
  split_ifs <;> rfl

omit [NeZero A] [NeZero S] in
-- The states and actions, and the rewards, of a history are measurable functions of it.
private theorem measurable_split (t : ℕ) :
    Measurable fun hist : DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) t ↦
      ((fun i ↦ (hist i).2.2.2.2 : Fin t → Fin H → ℝ),
        (fun i ↦ ((hist i).2.2.1, (hist i).2.2.2.1) :
          Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A))) :=
  (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).snd.snd.snd.snd).prodMk
    (measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply i).snd.snd.fst.prodMk (measurable_pi_apply i).snd.snd.snd.fst)

/-- **The decision of modified Monotonic Value Propagation is measurable in the history: for
$S \ge 1$ states, $A \ge 1$ actions, $K$ episodes, a confidence $\delta$ and every number $t$ of
rounds, the map from the histories of $t$ rounds to the policy $\pi^t$ of the algorithm is
measurable.**

Source: derived here. -/
theorem measurable_decision (K : ℕ) (δ : ℝ) (t : ℕ) :
    Measurable (decision (S := S) (A := A) (H := H) K δ t) := by
  have hGm : Measurable fun p : (Fin t → Fin H → ℝ) ×
      (Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) ↦
        fun h s ↦ policy K δ (build p.2 p.1) t h s :=
    measurable_from_prod_countable_left fun σ ↦ measurable_pi_iff.2 fun h ↦
      measurable_pi_iff.2 fun s ↦ measurable_policy_build K δ σ t h s
  convert hGm.comp (measurable_split t) using 1
  funext hist
  change (fun h s ↦ policy K δ (dataOf hist) t h s) = _
  rw [dataOf_eq_build]
  rfl

/-- **The optimistic action values computed from a history are measurable in it: for $S \ge 1$
states, $A \ge 1$ actions, $K$ episodes, a confidence $\delta$, a number $t$ of rounds, an episode
$k$, a step $h$, a state $s$ and an action $a$, the map from the histories of $t$ rounds to the
optimistic action value $Q^k_h(s, a)$ computed from their episodes is measurable.**

Source: derived here. -/
theorem measurable_actionValue_dataOf (K : ℕ) (δ : ℝ) (t k : ℕ) (h : Fin H) (s : Fin S)
    (a : Fin A) :
    Measurable fun hist : DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) t ↦
      actionValue K δ (dataOf hist) k h s a := by
  have hGm : Measurable fun p : (Fin t → Fin H → ℝ) ×
      (Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) ↦
        actionValue K δ (build p.2 p.1) k h s a :=
    measurable_from_prod_countable_left fun σ ↦
      measurable_backup_build K δ σ k h (measurable_valueToGo_build K δ σ k _) s a
  convert hGm.comp (measurable_split t) using 1
  funext hist
  rw [dataOf_eq_build]
  rfl

/-- **The optimistic values computed from a history are measurable in it: for $S \ge 1$ states,
$A \ge 1$ actions, $K$ episodes, a confidence $\delta$, a number $t$ of rounds, an episode $k$, a
step $h \le H$ and a state $s$, the map from the histories of $t$ rounds to the optimistic value
$V^k_h(s)$ computed from their episodes is measurable.**

Source: derived here. -/
theorem measurable_value_dataOf (K : ℕ) (δ : ℝ) (t k : ℕ) (h : Fin (H + 1)) (s : Fin S) :
    Measurable fun hist : DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) t ↦
      value K δ (dataOf hist) k h s := by
  have hGm : Measurable fun p : (Fin t → Fin H → ℝ) ×
      (Fin t → (Fin (H + 1) → Fin S) × (Fin H → Fin A)) ↦
        value K δ (build p.2 p.1) k h s :=
    measurable_from_prod_countable_left fun σ ↦ measurable_valueToGo_build K δ σ k _ s
  convert hGm.comp (measurable_split t) using 1
  funext hist
  rw [dataOf_eq_build]
  rfl

/-- **Modified Monotonic Value Propagation as a learner: for $K$ episodes and a confidence
$\delta$, the learner whose decision after each history is, with probability one, the policy of
the algorithm computed from the episodes of the history.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def learner (K : ℕ) (δ : ℝ) :
    DecisionMaking.Learner (Fin H → Fin S → Fin A) (Episode S A H) where
  kernel t := Kernel.deterministic (decision K δ t) (measurable_decision K δ t)
  isMarkovKernel_kernel _ := inferInstance

/-- **The run of modified Monotonic Value Propagation: for an environment, $K$ episodes and a
confidence $\delta$, the law of the history of the $K$ episodes, each played with the policy of
the algorithm computed from the earlier episodes, the episode drawn from the environment under that
policy.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def runLaw (env : Environment S A H) (K : ℕ) (δ : ℝ) :
    Measure (DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) K) :=
  DecisionMaking.historyLaw (model env) (learner K δ) K

end Cslib.MachineLearning.MonotonicValuePropagation
