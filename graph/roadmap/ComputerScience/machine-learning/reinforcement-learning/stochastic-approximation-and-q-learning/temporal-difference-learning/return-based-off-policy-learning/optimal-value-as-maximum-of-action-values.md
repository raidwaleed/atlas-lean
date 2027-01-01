# Optimal value as the maximum of the optimal action value

Let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite nonempty set of states $X$, a finite nonempty set of actions $A$, real rewards $r(x,a)$ and transition probabilities $P(x' \mid x,a)$ that are nonnegative and sum to $1$ over $x'$, and let $0 \le \gamma < 1$. Let $Q^*$ be the [optimal action value](optimal-action-value-fixed-point.md) and $V^*$ the [optimal value](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md). Then $\max_{a \in A} Q^*(x,a) = V^*(x)$ for every state $x$.

## Remarks

The statement also holds for an empty set of states, where it says nothing.

## Proof sketch

(outline; not compared with the source's proof)

$Q^*(x, \cdot)$ is the vector of [Q-values against $V^*$](optimal-action-value-from-the-optimal-value.md), and the fixed-point equation of $V^*$ says $V^*(x) = \max_a Q^*(x,a)$.

## Sources

- A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*, <https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf>, Section 1.1.3: equation (0.5) in the proof of Theorem 1.8 ($V^*(s) = \max_a Q^*(s,a)$); there $Q^*$ is the action value of an optimal policy, which equals $r + \gamma P V^*$.
