# Geodesics in complete metrically convex spaces

Let $(X, d)$ be a complete [metric space](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md) that is *metrically convex*: for any two distinct points $x, y \in X$ there is a point $z \in X$, different from $x$ and from $y$, with

$$d(x, z) + d(z, y) = d(x, y).$$

Then for any two points $x, y \in X$, with $\ell = d(x, y)$, there is a map $\gamma \colon [0, \ell] \to X$ with $\gamma(0) = x$, $\gamma(\ell) = y$ and $d(\gamma(s), \gamma(t)) = |s - t|$ for all $s, t \in [0, \ell]$. Continued by the value $x$ on $(-\infty, 0)$ and the value $y$ on $(\ell, \infty)$, it is a [geodesic segment](../geodesics-in-metric-spaces/is-geodesic-segment.md) from $x$ to $y$.

## Expansion

Consider the subsets $A$ of $X$ that contain $x$ and $y$ and on which the function $f(z) = d(x, z)$ satisfies $f(z) \le \ell$ and $|f(z) - f(w)| = d(z, w)$ for all $z, w \in A$. The set $\{x, y\}$ has this property, and so has the union of a nonempty chain of such sets. By Zorn's lemma there is a maximal such set $A$. It is closed in $X$, as its closure has the property too; so $A$ is complete, and its image $f(A)$ is closed in $[0, \ell]$. If $f(A) \ne [0, \ell]$, there are $u, v \in A$ with $f(u) < f(v)$ such that no value of $f$ on $A$ lies strictly between $f(u)$ and $f(v)$. By convexity there is a point $w$ between $u$ and $v$, and the triangle inequality shows that $A \cup \{w\}$ still has the property, against the choice of $A$. So $f$ is an isometry of $A$ onto $[0, \ell]$, and $\gamma$ is its inverse. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Menger's article and in Blumenthal's book for the theorem that two points of a complete convex metric space are joined by a metric segment, compare the statement with them and give the places.

## Depends on

- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Geodesic segment](../geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)

## Related topics

- [Geodesic metric space](../geodesics-in-metric-spaces/is-geodesic-space.md)

## Sources

- K. Menger, “Untersuchungen über allgemeine Metrik”, *Mathematische Annalen* 100 (1928), 75–163 (not read; unverified).
- L. M. Blumenthal, *Theory and Applications of Distance Geometry*, Oxford University Press, 1953 (not read; unverified).
