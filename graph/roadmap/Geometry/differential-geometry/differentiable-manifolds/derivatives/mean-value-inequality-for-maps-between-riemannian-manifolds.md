# Mean value inequality for maps between Riemannian manifolds

Let $M$ and $N$ be connected finite-dimensional smooth real manifolds without boundary, with continuous Riemannian metrics. Let $d_M$ and $d_N$ be their Riemannian distances: the distance of two points is the infimum of the lengths of the curves of class $C^1$, defined on $[0,1]$, that join them. Let $f\colon M \to N$ be a map of class $C^1$ and $L \ge 0$ a real number such that

$$\lVert df_p(v) \rVert \le L \, \lVert v \rVert \qquad \text{for all } p \in M \text{ and } v \in T_pM.$$

Then

$$d_N(f(p), f(q)) \le L \, d_M(p, q) \qquad \text{for all } p, q \in M.$$

## Expansion

If $\gamma$ is a curve of class $C^1$ from $p$ to $q$, then $f \circ \gamma$ is a curve of class $C^1$ from $f(p)$ to $f(q)$, and its length is at most $L$ times the length of $\gamma$. The infimum over $\gamma$ gives the inequality. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lee's book for the comparison of Riemannian distances under a map with bounded differential, compare the statement with it and give the place.

## Depends on

- [Length of a path in a manifold](../riemannian-geometry/riemannian-distance-and-lengths-of-curves/length-of-a-path-in-a-manifold.md)
- [Riemannian extended distance](../riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)
- [The derivative of a map at a point](derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)

## Proof depends on

- [Chain rule for the derivative](derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)

## Sources

- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176, Springer, 2018 (not read; unverified).
