# Optimal action value in terms of the optimal value

Let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite nonempty set of states $X$, a finite nonempty set of actions $A$, real rewards $r(x,a)$ and transition probabilities $P(x' \mid x,a)$ that are nonnegative and sum to $1$ over $x'$, and let $0 \le \gamma < 1$. Let $Q^*$ be the [optimal action value](optimal-action-value-fixed-point.md) and $V^*$ the [optimal value](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md). Then, for every state $x$ and action $a$,

$$Q^*(x,a) = r(x,a) + \gamma \sum_{x' \in X} P(x' \mid x,a)\, V^*(x') .$$

The right side is the [Q-value](../../../../../heuristic-search-and-planning/value-iteration/q-value.md) of $a$ in $x$ against $V^*$.

## Remarks

The statement also holds for an empty set of states, where it says nothing.

## Proof sketch

(outline; not compared with the source's proof)

Let $T$ be the [Bellman optimality operator on Q-functions](q-function-bellman-optimality-operator.md), and let $Q(x,a)$ be the right side. $Q(x, \cdot)$ is the vector of Q-values against $V^*$, and the fixed-point equation of $V^*$ says $V^*(x) = \max_a Q(x,a)$. Substituting into the definition of $T$ gives $(TQ)(x,a) = r(x,a) + \gamma \sum_{x'} P(x' \mid x,a) V^*(x') = Q(x,a)$. So $Q = Q^*$, by the [uniqueness of the fixed point](uniqueness-of-the-optimality-fixed-point.md).

## Sources

- A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*, <https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf>, Section 1.1.3, where $Q^*$ is the action value of an optimal policy, which equals $r + \gamma P V^*$.
