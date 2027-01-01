# Optimal action value of a discounted Markov decision process

Let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite nonempty set of states $X$, a finite nonempty set of actions $A$, real rewards $r(x,a)$ and transition probabilities $P(x' \mid x,a)$ that are nonnegative and sum to $1$ over $x'$, and let $0 \le \gamma < 1$. Let $T$ be the [Bellman optimality operator on Q-functions](q-function-bellman-optimality-operator.md).

The *optimal action value* of $M$ with discount $\gamma$ is the unique Q-function $Q^* : X \times A \to \mathbb{R}$ with $TQ^* = Q^*$. It exists and is unique because $T$ is a $\gamma$-contraction in the sup norm.

See [Bellman optimality equation for the optimal action value](bellman-equation-of-the-optimal-action-value.md) for this equation written out, [Uniqueness of the optimal action value of a discounted Markov decision process as a fixed point](uniqueness-of-the-optimality-fixed-point.md) for the uniqueness, [Optimal action value in terms of the optimal value](optimal-action-value-from-the-optimal-value.md) for the formula $Q^*(x,a) = r(x,a) + \gamma \sum_{x'} P(x' \mid x,a)\, V^*(x')$, and [Optimal value as the maximum of the optimal action value](optimal-value-as-maximum-of-action-values.md) for $\max_a Q^*(x,a) = V^*(x)$, where $V^*$ is the [optimal value](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md).

## Remarks

The set of states may also be empty. There is then exactly one Q-function, and it is $Q^*$.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1, equation (2) and the sentence after it (the fixed point of $T$ is $Q^*$, citing Puterman 1994).
- A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*, <https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf>, Section 1.1.3: Theorem 1.8 (a Q-function equals $Q^*$ if and only if it satisfies the Bellman optimality equations); there $Q^*$ is the action value of an optimal policy, which equals $r + \gamma P V^*$.
