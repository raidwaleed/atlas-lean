/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.SampleComplexityOfExploration
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic

/-!
# Runs of a learner that may stop, in a decision process with payoffs at the states

A Markov decision process has states $1, \dots, N$, actions $1, \dots, k$, transition probabilities
$P(i, a, j)$, and at each state $i$ a payoff law $\mu_i$ on $[0, R_{\max}]$ with mean $R(i)$. A
learner acts from a start state $i_0$: at each time $t$, in the state $i_t$, it receives a payoff
$r_t$ drawn from $\mu_{i_t}$, given everything so far; then, from the history and $r_t$, and
possibly at random, it either stops or chooses an action $a_t$; and the next state $i_{t+1}$ is
drawn from $P(i_t, a_t, \cdot)$. After a stop nothing happens any more. The law of the infinite run
is the measure of the Ionescu–Tulcea theorem for these steps.

**Setting.** A run is a point of `RunPoint (Fin N) (Option (Fin k))` at every time, the run space of
`SampleComplexityOfExploration`: its point at time $0$ is $i_0$, and its point at time $t + 1$ is
$(a_t, r_t, i_{t+1})$, with $a_t = $ `none` for a stop. After a stop at time $t$ the points are
$(\text{none}, 0, i_t)$ for ever. Here $r_t$ is the payoff at $i_t$, received before $a_t$ is
chosen. The actions with a stop carry the discrete σ-algebra, the payoffs the Borel sets.

* `PayoffMDP`, `PayoffMDP.meanPayoff`, `PayoffMDP.toMDP`: the process, the means $R(i)$, and the
  Markov decision process with reward $R(i)$ for every action at $i$.
* `Learner`: a learner, a Markov kernel at each time from the history and the current payoff to the
  actions with a stop.
* `isStopped`, `stepKernel`, `runLaw`: whether a history has stopped, the law of the next point, and
  the law of the run.

**Reading.** With one state, one action and the point mass at $1$ as payoff law, the mean payoff is
$1$; after a stop the move keeps the state (tests).

## References

* M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
  Learning* 49 (2002), 209–232, Section 2 and Section 5 (the learning protocol of the E3 algorithm).
-/

@[expose] public section

noncomputable section

namespace CSLibExt.Algorithms.Lean.MDP.E3Run

open MeasureTheory ProbabilityTheory Finset Preorder Cslib.Algorithms.Lean.MarkovDecision

/-- **The discrete σ-algebra on the actions with a stop: for every $k$, every set of actions
$1, \dots, k$ and the stop is measurable.**

Source: derived here. -/
instance instMeasurableSpaceOptionFin (k : ℕ) : MeasurableSpace (Option (Fin k)) := ⊤

/-- **For every $k$, the σ-algebra on the actions with a stop is discrete: every set is
measurable.**

Source: derived here. -/
instance instDiscreteMeasurableSpaceOptionFin (k : ℕ) : DiscreteMeasurableSpace (Option (Fin k)) :=
  ⟨fun _ => trivial⟩

/-- **A Markov decision process with payoffs at the states: for $N$ states, $k$ actions and a real
$R_{\max}$, transition probabilities $P(i, a, j) \ge 0$ with $\sum_j P(i, a, j) = 1$, and for every
state $i$ a probability measure $\mu_i$ on the reals, the payoff law, under which the payoff lies in
$[0, R_{\max}]$ almost surely.**

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
Learning* 49 (2002), 209–232, Definition 1, where the payoff distributions have means in
$[0, R_{\max}]$ and variances at most $\mathrm{Var}_{\max}$; here the payoffs themselves lie in
$[0, R_{\max}]$. -/
structure PayoffMDP (N k : ℕ) (Rmax : ℝ) where
  /-- The probability $P(i, a, j)$ of moving from $i$ to $j$ under the action $a$. -/
  prob : Fin N → Fin k → Fin N → ℝ
  /-- The transition probabilities are nonnegative. -/
  prob_nonneg : ∀ i a j, 0 ≤ prob i a j
  /-- The transition probabilities from a state under an action sum to $1$. -/
  sum_prob : ∀ i a, ∑ j, prob i a j = 1
  /-- The payoff law $\mu_i$ of the state $i$. -/
  payoffLaw : Fin N → Measure ℝ
  /-- Each payoff law is a probability measure. -/
  isProbabilityMeasure_payoffLaw : ∀ i, IsProbabilityMeasure (payoffLaw i)
  /-- Payoffs lie in $[0, R_{\max}]$ almost surely. -/
  ae_mem_Icc : ∀ i, ∀ᵐ r ∂payoffLaw i, r ∈ Set.Icc (0 : ℝ) Rmax

namespace PayoffMDP

attribute [instance] isProbabilityMeasure_payoffLaw

variable {N k : ℕ} {Rmax : ℝ} (M : PayoffMDP N k Rmax)

/-- **The mean payoff of a state: for a Markov decision process with payoffs at the states and a
state $i$, the mean $R(i) = \int r \, d\mu_i(r)$ of its payoff law.**

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
Learning* 49 (2002), 209–232, Definition 1, the mean $R_M(i)$. -/
def meanPayoff (i : Fin N) : ℝ := ∫ r, r ∂M.payoffLaw i

/-- **The Markov decision process of the means: for a Markov decision process with payoffs at the
states, the Markov decision process on the same states and actions with the same transition
probabilities and the reward $R(i)$ for every action at $i$.**

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
Learning* 49 (2002), 209–232, Definition 1. -/
def toMDP : MDP (Fin N) (Fin k) ℝ := ⟨fun i _ => M.meanPayoff i, M.prob⟩

/-- **For a Markov decision process with payoffs at the states, the Markov decision process of the
means is stochastic: its transition probabilities are nonnegative and sum to $1$.**

Source: derived here. -/
theorem stochastic_toMDP : M.toMDP.Stochastic := ⟨M.prob_nonneg, M.sum_prob⟩

/-- **The law of the next state: for a Markov decision process with payoffs at the states, a state
$i$ and an action $a$, the probability mass function $j \mapsto P(i, a, j)$ on the states.**

Source: introduced here as notation. -/
def transitionPMF (i : Fin N) (a : Fin k) : PMF (Fin N) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (M.prob i a j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => M.prob_nonneg i a j, M.sum_prob,
      ENNReal.ofReal_one]

/-- **The move: for a Markov decision process with payoffs at the states, the Markov kernel that
sends a state $i$ and an action $a$ to the law $P(i, a, \cdot)$ of the next state, and a state $i$
and a stop to the point mass at $i$.**

Source: introduced here as notation. -/
def moveKernel : Kernel (Fin N × Option (Fin k)) (Fin N) :=
  Kernel.ofFunOfCountable fun p => match p.2 with
    | none => Measure.dirac p.1
    | some a => (M.transitionPMF p.1 a).toMeasure

/-- **For a Markov decision process with payoffs at the states, the move is a Markov kernel: each
law of the next state is a probability measure.**

Source: derived here. -/
instance instIsMarkovKernelMoveKernel : IsMarkovKernel M.moveKernel :=
  ⟨fun p => by
    rcases p with ⟨i, _ | a⟩
    · change IsProbabilityMeasure (Measure.dirac i); infer_instance
    · change IsProbabilityMeasure (M.transitionPMF i a).toMeasure; infer_instance⟩

/-- **The payoffs: for a Markov decision process with payoffs at the states, the kernel that sends a
state $i$ to its payoff law $\mu_i$.**

Source: introduced here as notation. -/
def payoffKernel : Kernel (Fin N) ℝ := Kernel.ofFunOfCountable M.payoffLaw

/-- **For a Markov decision process with payoffs at the states, the payoffs form a Markov kernel:
each payoff law is a probability measure.**

Source: derived here. -/
instance instIsMarkovKernelPayoffKernel : IsMarkovKernel M.payoffKernel :=
  ⟨fun i => by change IsProbabilityMeasure (M.payoffLaw i); infer_instance⟩

end PayoffMDP

variable {N k : ℕ}

/-- **A history up to time $t$: for $N$ states, $k$ actions and a time $t$, a sequence
$(i_0, (a_0, r_0, i_1), \dots, (a_{t-1}, r_{t-1}, i_t))$ of a start state and, for each earlier
time, the action or stop, the payoff and the next state.** It has the product σ-algebra.

Source: introduced here as notation. -/
abbrev RunHistory (N k t : ℕ) := Π i : Iic t, RunPoint (Fin N) (Option (Fin k)) i

/-- **A learner: for $N$ states and $k$ actions, at every time $t$ a Markov kernel from the history
up to time $t$ and the payoff just received to the actions with a stop, the law of $a_t$.** A
deterministic learner has point masses as laws; the learner may use its own randomness.

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
Learning* 49 (2002), 209–232, Section 2 and Section 5, the learners of their Theorem 3. -/
structure Learner (N k : ℕ) where
  /-- The law of the action or stop at time $t$ given the history and the payoff $r_t$. -/
  actionKernel (t : ℕ) : Kernel (RunHistory N k t × ℝ) (Option (Fin k))
  /-- Each law is a probability measure. -/
  isMarkovKernel_actionKernel (t : ℕ) : IsMarkovKernel (actionKernel t)

attribute [instance] Learner.isMarkovKernel_actionKernel

/-- **Whether a history has stopped: for a time $t$ and a history up to time $t$, true when
$t \ge 1$ and the action at time $t - 1$ is a stop.** On a run, after a stop every later action is a
stop, so there this says that the learner stopped before $t$.

Source: introduced here as notation. -/
def isStopped : (t : ℕ) → RunHistory N k t → Bool
  | 0, _ => false
  | t + 1, h => (h ⟨t + 1, mem_Iic.2 le_rfl⟩).1.isNone

/-- **For every time $t$, whether a history up to time $t$ has stopped is a measurable function of
the history.**

Source: derived here. -/
theorem measurable_isStopped (t : ℕ) : Measurable (isStopped (N := N) (k := k) t) := by
  cases t with
  | zero => exact measurable_const
  | succ t =>
    have h1 : Measurable fun h : RunHistory N k (t + 1) => h ⟨t + 1, mem_Iic.2 le_rfl⟩ :=
      measurable_pi_apply _
    exact (measurable_of_countable Option.isNone).comp (measurable_fst.comp h1)

/-- **For every time $t$, the histories up to time $t$ that have stopped form a measurable set.**

Source: derived here. -/
theorem measurableSet_isStopped (t : ℕ) :
    MeasurableSet {h : RunHistory N k t | isStopped t h = true} :=
  measurable_isStopped t (measurableSet_singleton true)

variable {Rmax : ℝ} (M : PayoffMDP N k Rmax) (L : Learner N k)

/-- **The step of a learner that has not stopped: for a Markov decision process with payoffs at the
states, a learner and a time $t$, the kernel that sends a history up to time $t$ ending in $i_t$ to
the law of $(a_t, r_t, i_{t+1})$, where $r_t \sim \mu_{i_t}$, then $a_t$ is drawn from the law of
the learner after the history and $r_t$, then $i_{t+1} \sim P(i_t, a_t, \cdot)$, and $i_{t+1} = i_t$
after a stop.**

Source: introduced here as notation. -/
def liveKernel (t : ℕ) : Kernel (RunHistory N k t) (RunPoint (Fin N) (Option (Fin k)) (t + 1)) :=
  (((M.payoffKernel.comap (RunPoint.lastState t) (RunPoint.measurable_lastState t)) ⊗ₖ
      L.actionKernel t) ⊗ₖ
    M.moveKernel.comap (fun q => (RunPoint.lastState t q.1, q.2.2))
      (((RunPoint.measurable_lastState t).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).map
    (fun x => (x.1.2, x.1.1, x.2))

/-- **The step of a run: for a Markov decision process with payoffs at the states, a learner and a
time $t$, the kernel that sends a history up to time $t$ to the law of the point at time $t + 1$:
the point mass at $(\text{none}, 0, i_t)$ after a stop, and the step of the learner otherwise.**

Source: introduced here as notation. -/
def stepKernel (t : ℕ) : Kernel (RunHistory N k t) (RunPoint (Fin N) (Option (Fin k)) (t + 1)) :=
  Kernel.piecewise (measurableSet_isStopped t)
    (Kernel.deterministic (fun h => ((none : Option (Fin k)), (0 : ℝ), RunPoint.lastState t h))
      (measurable_const.prodMk (measurable_const.prodMk (RunPoint.measurable_lastState t))))
    (liveKernel M L t)

/-- **For a Markov decision process with payoffs at the states, a learner and a time $t$, the step
of a learner that has not stopped is a Markov kernel.**

Source: derived here. -/
instance instIsMarkovKernelLiveKernel (t : ℕ) : IsMarkovKernel (liveKernel M L t) := by
  unfold liveKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- **For a Markov decision process with payoffs at the states, a learner and a time $t$, the step
of a run is a Markov kernel.**

Source: derived here. -/
instance instIsMarkovKernelStepKernel (t : ℕ) : IsMarkovKernel (stepKernel M L t) := by
  unfold stepKernel
  infer_instance

/-- **The law of the run: for a Markov decision process with payoffs at the states, a learner and a
start state $i_0$, the law of the infinite run $(i_0, (a_0, r_0, i_1), \dots)$ given by the
Ionescu–Tulcea theorem for the steps, from the point mass at $i_0$.**

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
Learning* 49 (2002), 209–232, Section 5, the runs of the learner in their Theorem 3. -/
def runLaw (i₀ : Fin N) : Measure (Π n, RunPoint (Fin N) (Option (Fin k)) n) :=
  Kernel.trajMeasure (X := RunPoint (Fin N) (Option (Fin k))) (Measure.dirac i₀) (stepKernel M L)

/-- **For a Markov decision process with payoffs at the states, a learner and a start state, the law
of the run is a probability measure.**

Source: derived here. -/
instance instIsProbabilityMeasureRunLaw (i₀ : Fin N) : IsProbabilityMeasure (runLaw M L i₀) := by
  unfold runLaw
  infer_instance

end CSLibExt.Algorithms.Lean.MDP.E3Run
