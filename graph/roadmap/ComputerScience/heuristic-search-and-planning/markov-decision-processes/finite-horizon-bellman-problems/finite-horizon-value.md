# Finite-horizon value

Consider a Markov decision process with a finite state set $S$, a finite nonempty action set $A$, real rewards $r(s, a)$ and real transition weights $P(s, a, s')$. The weights need not be nonnegative or sum to $1$ over $s'$.

For any real discount $\gamma$ and $k = 0, 1, \ldots$, define the $k$-step value $V_k : S \to \mathbb{R}$ by $V_0(s) = 0$ and

$$V_{k+1}(s) = \max_{a \in A} \Big( r(s, a) + \gamma \sum_{s' \in S} P(s, a, s')\, V_k(s') \Big).$$

For the optimality interpretation, suppose $\gamma \ge 0$ and $P(s, a, \cdot)$ is a probability distribution on $S$ for every state $s$ and action $a$. See [the optimal policy theorem](exists-finite-horizon-optimal-policy.md) for why $V_k(s)$ is the maximum [expected discounted return](finite-horizon-policy-value.md) over $k$ steps from $s$ among deterministic policies that choose actions by state and number of steps remaining.
