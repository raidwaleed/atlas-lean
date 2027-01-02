# Finitely supported optimal strategies in separable zero-sum games

Let $X$ and $Y$ be nonempty [compact](../../../../Topology/topological-spaces/compact-space.md) topological spaces, let $m \ge 1$, and let $f_1, \dots, f_m \colon X \to \mathbb{R}$ and $g_1, \dots, g_m \colon Y \to \mathbb{R}$ be continuous functions. Consider the zero-sum game in which the first player chooses $x \in X$, the second player chooses $y \in Y$, and the second player pays

$$
K(x, y) = \sum_{i=1}^{m} f_i(x) \, g_i(y)
$$

to the first player.

Then there are a real number $v$, points $x_1, \dots, x_k \in X$ with weights $p_1, \dots, p_k > 0$, and points $y_1, \dots, y_l \in Y$ with weights $q_1, \dots, q_l > 0$, where $1 \le k \le m + 1$, $1 \le l \le m + 1$, $\sum_a p_a = 1$ and $\sum_b q_b = 1$, such that

$$
\sum_{b=1}^{l} q_b \, K(x, y_b) \ \le \ v \ \le \ \sum_{a=1}^{k} p_a \, K(x_a, y) \qquad \text{for all } x \in X, \ y \in Y.
$$

In other words, the first player secures at least $v$ with a mixed strategy on at most $m + 1$ points, and the second player concedes at most $v$ with a mixed strategy on at most $m + 1$ points.

## Expansion

Put $f = (f_1, \dots, f_m) \colon X \to \mathbb{R}^m$ and $g = (g_1, \dots, g_m) \colon Y \to \mathbb{R}^m$, so that $K(x, y)$ is the scalar product of $f(x)$ and $g(y)$. Let $F$ and $G$ be the convex hulls of the images $f(X)$ and $g(Y)$. They are nonempty compact convex subsets of $\mathbb{R}^m$, since the convex hull of a compact subset of $\mathbb{R}^m$ is compact. The scalar product is continuous and linear in each variable, so by a minimax theorem there are $u^* \in F$ and $w^* \in G$ with $u \cdot w^* \le u^* \cdot w^* \le u^* \cdot w$ for all $u \in F$ and $w \in G$. Put $v = u^* \cdot w^*$. By Carathéodory's theorem $u^*$ is a convex combination, with positive weights, of at most $m + 1$ points $f(x_a)$, and $w^*$ is a convex combination, with positive weights, of at most $m + 1$ points $g(y_b)$. The inequalities for $u = f(x)$ and $w = g(y)$ are the assertion. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Dresher, Karlin and Shapley for polynomial games and in that of Stein, Ozdaglar and Parrilo for separable games, compare the statement and the bound for the number of points with them and give the places.

## Depends on

- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [A saddle point for a semicontinuous payoff](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/sion-s-minimax-theorem/a-saddle-point-for-a-semicontinuous-payoff.md)
- [Carathéodory's convexity theorem](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)

## Sources

- M. Dresher, S. Karlin and L. S. Shapley, "Polynomial games", in *Contributions to the Theory of Games*, volume I, Annals of Mathematics Studies 24, Princeton University Press, 1950 (not read; unverified).
- N. D. Stein, A. Ozdaglar and P. A. Parrilo, "Separable and low-rank continuous games", *International Journal of Game Theory* 37 (2008), 475–504 (not read; unverified).
