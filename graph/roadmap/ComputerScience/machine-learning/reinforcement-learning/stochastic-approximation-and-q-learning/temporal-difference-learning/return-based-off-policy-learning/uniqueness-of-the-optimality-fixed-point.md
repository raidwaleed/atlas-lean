# Uniqueness of the optimal action value of a discounted Markov decision process as a fixed point

Let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite nonempty set of states $X$, a finite nonempty set of actions $A$, real rewards $r(x,a)$ and transition probabilities $P(x' \mid x,a)$ that are nonnegative and sum to $1$ over $x'$, and let $0 \le \gamma < 1$. Let $T$ be the [Bellman optimality operator on Q-functions](q-function-bellman-optimality-operator.md) and $Q^*$ the [optimal action value](optimal-action-value-fixed-point.md). Then every Q-function $Q : X \times A \to \mathbb{R}$ with $TQ = Q$ equals $Q^*$.

## Remarks

The statement also holds for an empty set of states, where there is exactly one Q-function.

## Proof sketch

(outline; not compared with the source's proof)

Let $\|\cdot\|$ be the sup norm. For uniqueness, $|\max_{a'} f(a') - \max_{a'} g(a')| \le \max_{a'} |f(a') - g(a')|$ gives $\|TQ - TQ'\| \le \gamma \|Q - Q'\|$, so two fixed points coincide.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1, equation (2).
- A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*, <https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf>, Section 1.1.3: Theorem 1.8 (a Q-function equals $Q^*$ if and only if it satisfies the Bellman optimality equations); there $Q^*$ is the action value of an optimal policy, which equals $r + \gamma P V^*$.
