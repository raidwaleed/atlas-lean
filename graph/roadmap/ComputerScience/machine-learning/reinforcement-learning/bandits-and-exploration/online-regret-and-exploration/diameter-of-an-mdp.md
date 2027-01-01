# Diameter of a Markov decision process

Let $M$ be a Markov decision process with a finite
set of states $S$, a finite set of actions $A$ and transition probabilities $p(s' \mid s, a)$ that
are nonnegative and sum to $1$ over $s'$. For a stationary deterministic policy $\pi : S \to A$
and states $s, s'$, let $T(s' \mid M, \pi, s)$ be the first time step $t \ge 1$ at which the state
is $s'$ when $\pi$ is run on $M$ from $s$, or $\infty$ if there is none, with expectation
$\mathbb{E}[T(s' \mid M, \pi, s)] = \sum_{t \ge 0} P(T > t) \in [0, \infty]$. The diameter of $M$
is

$$D(M) = \sup_{s \ne s'} \inf_{\pi : S \to A} \mathbb{E}\big[T(s' \mid M, \pi, s)\big],$$

the supremum over the ordered pairs of distinct states and the infimum over the stationary
deterministic policies, both over finite sets and taken in $[0, \infty]$, with the conventions that
a supremum over no pairs is $0$ and an infimum over no policies is $\infty$.

## Remarks

The diameter depends only on the transition structure, not on the rewards. It is the time scale on which a learner that has drifted into a poor part of the state space can return to a good part, which is why it enters the bound in [Regret bound for UCRL2](ucrl2-regret/regret-bound-for-ucrl2.md) and the [regret lower bound for MDPs with a given diameter](regret-lower-bound-for-given-diameter.md). In a communicating MDP the optimal long-run average reward does not depend on the initial state. Write $S$ and $A$ for the numbers of states and actions in the bounds below. Jaksch, Ortner and Auer also show that, for an initial state drawn from one fixed distribution $d_0$, the minimal expected times to reach the states of a set $U$ from it, summed over $U$, are at least $\min\sum_k k\,n_k$ over integers $n_k$ indexed by $k\ge0$ satisfying $0 \le n_k \le A^k$ with $\sum_k n_k = |U|$; with $d_0$ a point mass and $U$ the whole state space (counting a hit at time zero for the starting state) this gives $D(M) \ge \log_A S - 3$ for every MDP with $S$ states and $A \ge 2$ actions, so the diameter cannot be bounded as the state space grows with $A$ fixed. The diameter can be arbitrarily large, and with $S$ and $A$ fixed it is not always minimized by an MDP with deterministic transitions.

## Sources

- [T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning* (Definition 1)](<https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf>) (not read; unverified), which writes the supremum and the infimum as a maximum and a minimum, for a Markov decision process with at least two states (not read; unverified). The conventions for fewer than two states and for no actions are added here.
