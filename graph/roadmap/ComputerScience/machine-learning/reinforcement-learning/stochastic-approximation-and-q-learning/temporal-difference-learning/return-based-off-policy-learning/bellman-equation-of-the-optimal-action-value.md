# Bellman optimality equation for the optimal action value

Let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite nonempty set of states $X$, a finite nonempty set of actions $A$, real rewards $r(x,a)$ and transition probabilities $P(x' \mid x,a)$ that are nonnegative and sum to $1$ over $x'$, and let $0 \le \gamma < 1$. Let $T$ be the [Bellman optimality operator on Q-functions](q-function-bellman-optimality-operator.md) and $Q^*$ the [optimal action value](optimal-action-value-fixed-point.md). Then $TQ^* = Q^*$, that is, for every state $x$ and action $a$,

$$Q^*(x,a) = r(x,a) + \gamma \sum_{x' \in X} P(x' \mid x,a) \max_{a' \in A} Q^*(x',a') .$$

## Remarks

The statement also holds for an empty set of states, where it says nothing.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1, equation (2).
- A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*, <https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf>, Section 1.1.3: Theorem 1.8 (a Q-function equals $Q^*$ if and only if it satisfies the Bellman optimality equations); there $Q^*$ is the action value of an optimal policy, which equals $r + \gamma P V^*$.
