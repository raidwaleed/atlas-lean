# Uniform suboptimality gaps and geometric leakage

Let $M_{a^\ast}$ be a [leaking complete graph process](leaking-complete-graph-processes.md) with horizon $H\ge2$, designated action $a^\ast\in\{2,\ldots,m\}$, initial state $1$ and absorbing state $f$. For $1\le h\le H$ let $V_h^\ast$ and $Q_h^\ast$ be the optimal state and action values for the signed rewards from stage $h$ through $H$. Define the suboptimality gap by

$$
\Delta_h(s,j)=V_h^\ast(s)-Q_h^\ast(s,j).
$$

Every positive gap is at least $1/24$, including at the last stage. The unique optimal action at each numbered state is $a^\ast$, including at state $a^\ast$ itself. At $f$ action $1$ has gap zero and every other action has gap one.

At the initial state the stronger bound is

$$
V_1^\ast(1)=1/3,\qquad \Delta_1(1,j)\ge5/24\quad(j\ne a^\ast).
$$

Let $S_h$ be the state just before the action at stage $h$. For every history-dependent randomized policy $\pi$ starting from $S_1=1$,

$$
\mathbb P_\pi(S_h\ne f)\le 2^{-(h-1)}\qquad(1\le h\le H).
$$

Equality holds at $h=1$. The action distribution may change with the stage and the full observed history.

## Depends on

- [Leaking complete graph processes](leaking-complete-graph-processes.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md), with stages numbered from one and rewards in $[-1,1]$.
- [Optimal action value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-action-value.md), with the same conventions.
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

- [Backward values of a leaking complete-graph process](backward-values-of-a-leaking-complete-graph-process.md)
- [Probability of a one-step extension of a history](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/law-to-real-apply-succ.md)

## Sources

The gap and leakage bounds are derived here. The reference is background for the realizability of this kind of process.

- Y. Wang, R. Wang, and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable MDP with Constant Suboptimality Gap*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021) (not read; unverified).
