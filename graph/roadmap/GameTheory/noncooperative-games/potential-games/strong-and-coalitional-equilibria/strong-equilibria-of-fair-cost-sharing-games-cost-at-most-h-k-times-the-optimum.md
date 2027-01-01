# Strong equilibria of fair cost-sharing games cost at most H_k times the optimum

Let $G$ be a [fair connection game](../../atomic-congestion-games-with-affine-delays/atomic-congestion-efficiency/fair-connection-game-on-a-network.md) with $k$ players on a directed graph with finitely many edges, where parallel edges are allowed and every edge $e$ has a cost $c_e \ge 0$. At a profile $s$ every player $i$ chooses a simple directed path $s_i$ from its source to its sink and pays $\sum_{e \in s_i} c_e / n_e(s)$, where $n_e(s)$ is the number of players whose path uses $e$. Let $C(s)$ be the total cost of the edges that at least one player uses at $s$, and let $H_k = \sum_{j=1}^k 1/j$.

**Theorem.**

- Every [strong equilibrium](strong-equilibrium-strong-nash-equilibrium-and-k-resilience.md) $s$ of $G$ satisfies $C(s) \le H_k \cdot C(s^*)$ for every profile $s^*$.
- Strong equilibria need not exist. The fair connection game with the two players $1$ and $2$ on the directed edges $u_1 \to u_2$, $u_1 \to v$, $u_2 \to v$, $v \to w_1$, $v \to w_2$ and $w_1 \to w_2$ of costs $1, 2, 3, 3, 2, 1$, in which player $i$ connects $u_i$ to $w_i$, has no strong equilibrium.

## Remarks

The bound $C(s) \le H_k \cdot C(s^*)$ holds also when the graph has infinitely many edges: see [Strong equilibria of fair connection games with infinitely many edges](strong-equilibria-of-fair-connection-games-with-infinitely-many-edges.md).

## Proof sketch

The source's proof of Theorem 3.7 (p. 59) gives this: order the players so that, starting from the coalition of all players, at each step some player of the remaining coalition does not strictly gain if the coalition jointly switches to $s^*$. Removing players one at a time, the removed player's cost in $s$ is at most its share of the edges of its $s^*$-path among the players of the coalition, $\sum_{e\in s^*_j} c_e/m_e$, where $m_e$ is the number of players of the coalition, the removed one included, whose $s^*$-path uses $e$. These shares telescope to [Rosenthal's potential](../fair-cost-sharing-potential-eq.md) of $s^*$, $\sum_e c_e H_{n_e(s^*)}$, which is [at most $H_k$ times $C(s^*)$](../potential-le-harmonic-mul-network-cost.md). The costs of the players in $s$ add up to $C(s)$.

## Sources

- Amir Epstein, Michal Feldman and Yishay Mansour, "Strong Equilibrium in Cost Sharing Connection Games", Games and Economic Behavior 67 (2009), 51–68, Theorem 3.7 (the strong price of anarchy of a fair connection game with $n$ players is at most $H(n)$) and Theorem 3.6 (fair connection games without a strong equilibrium exist).
- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, 2013.
