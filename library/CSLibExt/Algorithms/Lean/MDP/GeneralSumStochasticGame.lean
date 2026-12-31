/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FixedSumStochasticGame

/-!
# General-sum stochastic games

A general-sum two-player stochastic game is played like a fixed-sum one: in each state the agent
and the adversary choose actions, both receive payoffs and the play moves to a random next state.
The two payoffs need not have a constant sum. What are the agent's $T$-step values, and do they
agree with those of fixed-sum games?

**Setting.** The states form a finite set $S$ with decidable equality, and the action sets $A$ of
the agent and $B$ of the adversary are finite; histories and policies are those of fixed-sum games.

* `GeneralSumStochasticGame`: payoffs $r$ of the agent and $r'$ of the adversary, real-valued, and
  stochastic transition probabilities $P(s, (a, b), s')$.
* `GeneralSumStochasticGame.withPayoffs`, `GeneralSumStochasticGame.jointPolicy`: the history with
  the payoffs recorded, and the policy on joint actions in which the two players draw their actions
  independently given the history.
* `GeneralSumStochasticGame.averageValue`, `GeneralSumStochasticGame.guaranteedValue`: the expected
  average $U(s, \pi, \rho, T)$ of the agent's payoffs over the first $T \ge 1$ steps, and its
  infimum $U(s, \pi, T)$ over the adversary's policies.
* `FixedSumStochasticGame.toGeneralSum`, `FixedSumStochasticGame.averageValue_toGeneralSum`,
  `FixedSumStochasticGame.guaranteedValue_toGeneralSum`: a fixed-sum game is a general-sum game, and
  its values are the ones defined here.

**Reading.** Only the agent's payoffs enter the values; the adversary's payoffs are recorded in the
histories, which the policies may read. Nothing is claimed about equilibria.

## References

* M. Kearns, Y. Mansour and S. Singh, *Fast Planning in Stochastic Games*, UAI 2000
* R. I. Brafman and M. Tennenholtz, *R-max – A General Polynomial Time Algorithm for Near-Optimal
  Reinforcement Learning*, Journal of Machine Learning Research 3 (2002), 213–231
-/

@[expose] public section

open Filter

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

/-- **General-sum two-player stochastic game: on a finite set $S$ of states, with actions $A$ of
the agent and $B$ of the adversary, real payoffs $r(s, (a, b))$ of the agent and $r'(s, (a, b))$ of
the adversary for every state $s$ and joint action $(a, b)$, and transition probabilities
$P(s, (a, b), s') \ge 0$ with $\sum_{s'} P(s, (a, b), s') = 1$.** The agent's payoffs and the
transition probabilities form the Markov decision process on the joint actions.

Source: the general-sum stochastic games of M. Kearns, Y. Mansour and S. Singh, *Fast Planning in
Stochastic Games*, UAI 2000, Section 2; written here as an extension of a Markov decision process.
-/
structure GeneralSumStochasticGame (S A B : Type u) [Fintype S] extends MDP S (A × B) ℝ where
  /-- The adversary's payoff $r'(s, (a, b))$ in the state $s$ when the agent plays $a$ and the
  adversary plays $b$. -/
  adversaryReward : S → A × B → ℝ
  /-- The transition probabilities are nonnegative, and those from a state under a joint action
  sum to $1$. -/
  stochastic : toMDP.Stochastic

namespace GeneralSumStochasticGame

variable {S A B : Type u} [Fintype S] (G : GeneralSumStochasticGame S A B)

/-- **The history with payoffs of a play: for a general-sum stochastic game with agent payoffs
$r$ and adversary payoffs $r'$ and a sequence $(s_0, (a_0, b_0), s_1, \dots, s_t)$ of states and
joint actions, the history that records at each step $i < t$ the state $s_i$, the joint action
$(a_i, b_i)$, the payoffs $(r(s_i, (a_i, b_i)), r'(s_i, (a_i, b_i)))$ and the state $s_{i+1}$.**

Source: the histories of R. I. Brafman and M. Tennenholtz, *R-max – A General Polynomial Time
Algorithm for Near-Optimal Reinforcement Learning*, Journal of Machine Learning Research 3 (2002),
Section 2.1; written here for general-sum games. -/
def withPayoffs :
    (t : ℕ) → MarkovDecision.History S (A × B) t → FixedSumStochasticGame.History S A B t
  | 0, s => s
  | t + 1, h => (withPayoffs t h.1, ((h.2.1, (G.reward (MarkovDecision.History.last t h.1) h.2.1,
      G.adversaryReward (MarkovDecision.History.last t h.1) h.2.1)), h.2.2))

/-- **The joint policy of two policies: for a general-sum stochastic game, an agent policy $\pi$ and
an adversary policy $\rho$, the policy on joint actions that, after a sequence $h$ of states and
joint actions, draws the agent's action from $\pi$ and the adversary's action from $\rho$,
independently, both at the history $h$ with its payoffs recorded.**

Source: the play of two policies in R. I. Brafman and M. Tennenholtz, *R-max – A General Polynomial
Time Algorithm for Near-Optimal Reinforcement Learning*, Journal of Machine Learning Research 3
(2002), Section 2.1; that the actions are drawn independently is a convention of this definition. -/
noncomputable def jointPolicy (π : FixedSumStochasticGame.Policy S A B A)
    (ρ : FixedSumStochasticGame.Policy S A B B) :
    HistoryPolicy (fun _ : S => (Set.univ : Set (A × B))) where
  actionLaw t h := InformationTheory.prodJoint (π t (G.withPayoffs t h)) (ρ t (G.withPayoffs t h))
  available_mass _ _ _ hab := (hab (Set.mem_univ _)).elim

variable [Fintype A] [Fintype B] [DecidableEq S]

/-- **T-step value of a policy pair in a general-sum stochastic game: for a general-sum stochastic
game with finitely many states, agent actions and adversary actions, the states with decidable
equality, agent payoffs $r$, a start state $s$, an agent policy $\pi$, an adversary policy $\rho$
and $T \ge 1$, the expected average of the agent's payoffs over the first $T$ steps,
$U(s, \pi, \rho, T) = \mathbb{E}\bigl[\frac{1}{T} \sum_{i < T} r(s_i, (a_i, b_i))\bigr]$, where
$s_0 = s$, at each step $i$ the actions $a_i$ and $b_i$ are drawn independently from $\pi$ and
$\rho$ at the history of the first $i$ steps with its payoffs, and $s_{i+1}$ is drawn from
$P(s_i, (a_i, b_i), \cdot)$.**

Source: the $T$-step value of R. I. Brafman and M. Tennenholtz, *R-max – A General Polynomial Time
Algorithm for Near-Optimal Reinforcement Learning*, Journal of Machine Learning Research 3 (2002),
Section 2.1; written here for general-sum games. -/
noncomputable def averageValue (s : S) (π : FixedSumStochasticGame.Policy S A B A)
    (ρ : FixedSumStochasticGame.Policy S A B B) (T : ℕ+) : ℝ :=
  HistoryPolicy.truncatedDiscountedValue G.toMDP G.stochastic (G.jointPolicy π ρ) s 1 T / (T : ℕ)

/-- **Guaranteed T-step value in a general-sum stochastic game: for a general-sum stochastic game
with finitely many states, agent actions and adversary actions, the states with decidable
equality, a start state $s$, an agent policy $\pi$ and $T \ge 1$, the infimum
$U(s, \pi, T) = \inf_\rho U(s, \pi, \rho, T)$ of the $T$-step values over all adversary policies
$\rho$.** The infimum is taken in the real numbers, where it is $0$ for a family that is empty or
not bounded below.

Source: the guaranteed value of R. I. Brafman and M. Tennenholtz, *R-max – A General Polynomial Time
Algorithm for Near-Optimal Reinforcement Learning*, Journal of Machine Learning Research 3 (2002),
Section 2.1; written here for general-sum games. -/
noncomputable def guaranteedValue (s : S) (π : FixedSumStochasticGame.Policy S A B A) (T : ℕ+) :
    ℝ :=
  ⨅ ρ : FixedSumStochasticGame.Policy S A B B, G.averageValue s π ρ T

/-- **The T-step value as an average of expected payoffs: for a general-sum stochastic game with
finitely many states, agent actions and adversary actions, the states with decidable equality, a
start state $s$, policies $\pi$ and $\rho$ and $T \ge 1$, $U(s, \pi, \rho, T)$ is
$\frac{1}{T} \sum_{i < T} \mathbb{E}[r(s_i, (a_i, b_i))]$.**

Source: derived here. -/
theorem averageValue_eq_sum_expectedReward (s : S) (π : FixedSumStochasticGame.Policy S A B A)
    (ρ : FixedSumStochasticGame.Policy S A B B) (T : ℕ+) :
    G.averageValue s π ρ T =
      (∑ t ∈ Finset.range T,
        HistoryPolicy.expectedReward G.toMDP G.stochastic (G.jointPolicy π ρ) s t) / (T : ℕ) := by
  rw [averageValue, HistoryPolicy.truncatedDiscountedValue_eq_sum]
  simp only [one_pow, one_mul]

end GeneralSumStochasticGame

namespace FixedSumStochasticGame

variable {S A B : Type u} [Fintype S] (G : FixedSumStochasticGame S A B)

/-- **A fixed-sum game as a general-sum game: for a fixed-sum stochastic game on a finite set of
states, the general-sum stochastic game with the same payoffs of the agent and of the adversary and
the same transition probabilities.**

Source: introduced here as notation. -/
def toGeneralSum : GeneralSumStochasticGame S A B where
  toMDP := G.toMDP
  adversaryReward := G.adversaryReward
  stochastic := G.stochastic

/-- **The same histories with payoffs: for a fixed-sum stochastic game on a finite set of states,
every sequence of states and joint actions has the same history with payoffs in the game and in its
general-sum game.**

Source: derived here. -/
theorem withPayoffs_toGeneralSum :
    ∀ (t : ℕ) (h : MarkovDecision.History S (A × B) t),
      G.toGeneralSum.withPayoffs t h = G.withPayoffs t h
  | 0, _ => rfl
  | t + 1, h => by
    simp only [GeneralSumStochasticGame.withPayoffs, withPayoffs, withPayoffs_toGeneralSum t h.1]
    rfl

/-- **The same joint policy: for a fixed-sum stochastic game on a finite set of states, an agent
policy $\pi$ and an adversary policy $\rho$, the joint policy of $\pi$ and $\rho$ is the same in
the game and in its general-sum game.**

Source: derived here. -/
theorem jointPolicy_toGeneralSum (π : Policy S A B A) (ρ : Policy S A B B) :
    G.toGeneralSum.jointPolicy π ρ = G.jointPolicy π ρ := by
  unfold GeneralSumStochasticGame.jointPolicy jointPolicy
  congr 1
  funext t h
  rw [withPayoffs_toGeneralSum]

variable [Fintype A] [Fintype B] [DecidableEq S]

/-- **The same T-step values: for a fixed-sum stochastic game with finitely many states, agent
actions and adversary actions, the states with decidable equality, a start state $s$, an agent
policy $\pi$, an adversary policy $\rho$ and $T \ge 1$, the $T$-step value $U(s, \pi, \rho, T)$ of
the game is that of its general-sum game.**

Source: derived here. -/
theorem averageValue_toGeneralSum (s : S) (π : Policy S A B A) (ρ : Policy S A B B) (T : ℕ+) :
    G.toGeneralSum.averageValue s π ρ T = G.averageValue s π ρ T := by
  rw [GeneralSumStochasticGame.averageValue, averageValue, jointPolicy_toGeneralSum]
  rfl

/-- **The same guaranteed values: for a fixed-sum stochastic game with finitely many states, agent
actions and adversary actions, the states with decidable equality, a start state $s$, an agent
policy $\pi$ and $T \ge 1$, the guaranteed value $U(s, \pi, T)$ of the game is that of its
general-sum game.**

Source: derived here. -/
theorem guaranteedValue_toGeneralSum (s : S) (π : Policy S A B A) (T : ℕ+) :
    G.toGeneralSum.guaranteedValue s π T = G.guaranteedValue s π T := by
  simp only [GeneralSumStochasticGame.guaranteedValue, guaranteedValue, averageValue_toGeneralSum]

end FixedSumStochasticGame

end Cslib.Algorithms.Lean.MarkovDecision
