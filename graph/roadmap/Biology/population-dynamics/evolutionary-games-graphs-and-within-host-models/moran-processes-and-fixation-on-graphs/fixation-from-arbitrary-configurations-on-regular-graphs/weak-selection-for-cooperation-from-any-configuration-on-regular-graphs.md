# Weak selection for cooperation from any configuration on regular graphs

Let $G$ be a finite connected $k$-regular simple graph on $N$ vertices, with $k \ge 1$. Each vertex holds a player who cooperates or defects, and the players play the donation game with all neighbours: a cooperator pays $c$ for each neighbour, and each neighbour of a cooperator receives $b$, where $b > c > 0$. When $S$ is the set of cooperators, the player at $u$ has the [payoff](../weak-selection-for-cooperation-from-any-configur/payoff.md) $\pi_S(u)$ and the fitness $1 + w\pi_S(u)$, where $w$ is the selection intensity.

- In a step of [birth–death (BD) updating](../weak-selection-for-cooperation-from-any-configur/bd-game-matrix.md), a player chosen with probability proportional to fitness reproduces, and the offspring replaces a uniformly random neighbour.
- In a step of [death–birth (DB) updating](../weak-selection-for-cooperation-from-any-configur/db-game-matrix.md), a uniformly random player dies, and the offspring of a neighbour, chosen with probability proportional to fitness, fills the vacancy.

For each rule, and for real $w$ so close to $0$ that every fitness is positive, let $\rho_S(w)$ be the [probability that cooperators take over](../evolutionary-dynamics-on-graphs/fixation-prob-from.md) from $S$: the limit, as $n \to \infty$, of the probability that all vertices cooperate after $n$ steps. Weak selection is said to favour cooperation from $S$ if $\rho_S(w) > |S|/N$ for all sufficiently small $w > 0$.

For a vertex $x$, let $f_1(x)$ and $f_0(x)$ be the fractions of [cooperating](../weak-selection-for-cooperation-from-any-configur/coop-freq.md) and [defecting](../weak-selection-for-cooperation-from-any-configur/defect-freq.md) neighbours of $x$, and let $f_{10}(x)$ be the [number of walks](../weak-selection-for-cooperation-from-any-configur/coop-defect-freq.md) $x \sim y \sim z$, with $z = x$ allowed, such that $y$ cooperates and $z$ defects, divided by $k^2$. Write $\bar f_1$, $\bar f_0$, $\bar f_{10}$ and $\overline{f_1 f_0}$ for the averages over the vertices of $f_1$, $f_0$, $f_{10}$ and the product $f_1 f_0$. Put

$$D = N \bar f_1 \bar f_0 - k \bar f_{10} - k\, \overline{f_1 f_0}.$$

The [critical ratio](../weak-selection-for-cooperation-from-any-configur/critical-ratio.md) $(b/c)^*(S)$ is $k (N \bar f_1 \bar f_0 - \bar f_{10}) / D$ if $D > 0$, and $\infty$ otherwise. Then the following hold.

1. Under BD updating, for every $S$, weak selection does not favour cooperation from $S$, and $\rho_S$ has at $w = 0$ the derivative

    $$-\frac{k}{2} \left( b \bar f_{10} + c N \bar f_1 \bar f_0 \right).$$

2. Under DB updating, for every $S$, $\rho_S$ has at $w = 0$ the derivative

    $$\frac{1}{2} \left( b D - c k \left( N \bar f_1 \bar f_0 - \bar f_{10} \right) \right).$$

3. Under DB updating, let $S$ contain at least one cooperator and leave at least one defector. Then $(b/c)^*(S) > 0$. If $b/c > (b/c)^*(S)$, weak selection favours cooperation from $S$. If $b/c < (b/c)^*(S)$, it does not, and for $k \ge 2$ then $\rho_S(w) < |S|/N$ for all sufficiently small $w > 0$.
4. For every $S$, the set $S$ and its complement have the same critical ratio.
5. Put $R_N = \dfrac{N - 2}{N/k - 2}$ if $N > 2k$, and $R_N = \infty$ otherwise. For every vertex $x$, $(b/c)^*(\{x\}) = R_N$.
6. Under DB updating, for $0 < n < N$, let $\bar\rho_n(w)$ be the average of $\rho_S(w)$ over all sets $S$ of $n$ vertices. If $b/c > R_N$, then $\bar\rho_n(w) > n/N$ for all sufficiently small $w > 0$. If $b/c < R_N$, it is not the case that $\bar\rho_n(w) > n/N$ for all sufficiently small $w > 0$, and for $k \ge 2$ then $\bar\rho_n(w) < n/N$ for all sufficiently small $w > 0$.

Without selection, $\rho_S(0) = |S|/N$ under both rules for every $S$. This follows from [Birth-death and death-birth fixation on regular weighted graphs](../evolutionary-dynamics-on-graphs/update-mechanisms-on-graph-structured-metapopulations/birth-death-and-death-birth-fixation-on-regular-weighted-graphs.md), for unit weights on the edges of $G$ and the birth and death parameters $1$: there the value is that of the well-mixed Moran process, which is $n/N$ for $n$ neutral mutants. It is not part of the formal statement.

See [Critical benefit-to-cost ratio on large regular graphs](critical-benefit-to-cost-ratio-on-large-regular-graphs.md) for the limit of the critical ratio, [Cooperation from one and from three cooperators on two small regular graphs](cooperation-from-one-and-from-three-cooperators-on-two-small-regular-graphs.md) for two examples, and [Computing the critical benefit-to-cost ratio from adjacency lists](computing-the-critical-benefit-to-cost-ratio-from-adjacency-lists.md) for an algorithm.

## Remarks

For $S = \varnothing$ or $S$ the set of all vertices the configuration is absorbing under both rules, for every $w \ge 0$. So $\rho_S(w) = |S|/N$ for every $w \ge 0$, and selection never strictly favours cooperation.

Item 3 does not decide the case $b/c = (b/c)^*(S)$.

The source's claims beyond the statement above. For $k \ge 2$, under BD updating, $\rho_S(w) < \rho_S(0)$ for all sufficiently small $w > 0$ from every $S$ with at least one cooperator and at least one defector.

## Proof sketch

For $w = 0$ both rules give the same process: each ordered pair $(u, v)$ of adjacent vertices is chosen with probability $1/(Nk)$, and $v$ takes the strategy of $u$. Let $d(S)$ be the derivative at $w = 0$ of $\sum_T P_w(S, T)\, |T|/N$, where $P_w$ is the transition matrix. The derivative $h(S)$ of $\rho_S$ at $w = 0$ is the function that vanishes at $\varnothing$ and at the full vertex set and satisfies $h(S) = d(S) + \mathbb E[h(S')]$, where $S'$ is the set of cooperators one step after $S$ for $w = 0$. So $h(S) = \sum_{t \ge 0} \mathbb E[d(S_t)]$, where $S_t$ is the set of cooperators after $t$ steps of the process for $w = 0$ from $S_0 = S$: the derivative is the sum, over the neutral process, of the expected change of the cooperator frequency caused by selection. The neutral process is a voter model, so this sum can also be expressed by the configuration $S$ and coalescence properties of random walks, which reduce to the averages of $f_1$, $f_0$, $f_{10}$ and $f_1 f_0$.

For a symmetric matrix $M$ on the vertices put $Q_M(S) = \sum_{y \in S,\, z \notin S} M_{yz}$. Let $A$ be the adjacency matrix and $J$ the matrix with all entries $1$. Computing the expected change of $Q_J$, $Q_A$ and $Q_{A^2}$ in one step shows that the solution is

$$h = \frac{(b - ck) Q_J - (b - c) Q_A - \frac{b}{k} Q_{A^2}}{2N} \quad \text{(DB)}, \qquad h = -\frac{b Q_A + c k Q_J}{2N} \quad \text{(BD)}.$$

With $N \bar f_1 \bar f_0 = Q_J/N$, $\bar f_{10} = Q_A/(kN)$ and $\overline{f_1 f_0} = Q_{A^2}/(k^2 N)$ these are the derivatives in items 1 and 2. For $S = \varnothing$ and for the full vertex set $\rho_S$ is constant. Now let $S$ and its complement be nonempty. Then the BD derivative is negative, and even its term with $b$ is negative: local competition outweighs the benefit of clustering. The DB derivative is $c/2$ times $D\,\frac bc - k (N \bar f_1 \bar f_0 - \bar f_{10})$, an affine function of $b/c$. If $D > 0$, its root is the critical ratio. Let in addition $k \ge 2$. If $D \le 0$, the DB derivative is negative for all $b > c > 0$, and the critical ratio is $\infty$; if $D > 0$, its sign is that of $b/c - (b/c)^*(S)$. For $k = 1$ the graph is a single edge, and under DB updating a single cooperator takes over with probability $1/2$. For every $S$, the three functions $Q_M$ take the same value at $S$ and at its complement, which gives item 4. For $S = \{x\}$ one has $Q_J = N - 1$, $Q_A = k$ and $Q_{A^2} = k^2 - k$, which gives item 5; item 6 follows from the averages of the three functions over all sets of $n$ vertices, which reproduce the threshold $R_N$ of a single cooperator.

## Sources

- Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs", *Scientific Reports* 6 (2016), 39181, Introduction, Eqs. (1)–(2); Results, "Critical benefit-to-cost ratios", Eqs. (3)–(7); and Methods, Theorems 3 and 6 and Proposition 10. <https://doi.org/10.1038/srep39181> (PMC5177945)
