# Optimal pure actions in convex zero-sum games on the unit square

Let $K \colon [0, 1]^2 \to \mathbb{R}$ be a continuous function such that for every $x \in [0, 1]$ the function $y \mapsto K(x, y)$ is convex on $[0, 1]$. Consider the zero-sum game in which the first player chooses $x$, the second player chooses $y$, and the second player pays $K(x, y)$ to the first player. Put

$$
v = \min_{0 \le y \le 1} \ \max_{0 \le x \le 1} K(x, y).
$$

Then there are a number $y_0 \in [0, 1]$ and a Borel probability measure $\mu$ on $[0, 1]$ such that

$$
K(x, y_0) \ \le \ v \ \le \ \int_{[0, 1]} K(s, y) \, d\mu(s) \qquad \text{for all } x, y \in [0, 1].
$$

In other words, the second player concedes at most $v$ with the pure action $y_0$, and the first player secures at least $v$ with the mixed strategy $\mu$, so against every mixed strategy of the second player some $x$ gives the first player at least $v$.

## Expansion

The game has a saddle point in mixed strategies: there are Borel probability measures $\mu$ and $\nu$ on $[0, 1]$ and a number $w$ with $\int K(x, t) \, d\nu(t) \le w \le \int K(s, y) \, d\mu(s)$ for all $x$ and $y$. Let $y_0 = \int t \, d\nu(t)$ be the mean of $\nu$. For fixed $x$ the set of the points $(t, z)$ with $0 \le t \le 1$ and $z \ge K(x, t)$ is closed and convex, so it contains the point $(y_0, \int K(x, t) \, d\nu(t))$. This means that $K(x, y_0) \le \int K(x, t) \, d\nu(t) \le w$. On the other hand, $\max_x K(x, y) \ge \int K(s, y) \, d\mu(s) \ge w$ for every $y$. Hence $w = v$, and the minimum over $y$ is attained at $y_0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Bohnenblust, Karlin and Shapley for games with a continuous convex payoff, compare the statement and the strategy sets with it and give the place.

## Depends on

- [Expected gain under independent mixed strategies](../../von-neumann-s-minimax-theorem/compact-mixed-minimax/expected-gain.md), for mixed strategies on the unit interval

## Proof depends on

- [Mixed minimax on the unit interval](../../von-neumann-s-minimax-theorem/compact-mixed-minimax/exists-mixed-minimax.md)
- [The integral of a function with values in a closed convex set lies in the set](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/integrals-stay-in-closed-convex-sets.md)

## Related topics

- [The pure maximin is attained and cannot exceed the attained pure minimax](../../von-neumann-s-minimax-theorem/attained-pure-security-levels.md)

## Sources

- H. F. Bohnenblust, S. Karlin and L. S. Shapley, "Games with continuous, convex pay-off", in *Contributions to the Theory of Games*, volume I, Annals of Mathematics Studies 24, Princeton University Press, 1950 (not read; unverified).
