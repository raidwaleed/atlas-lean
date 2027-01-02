# The quotient of the closed disk by its boundary sphere is a sphere

For $n\ge1$, let $D^n=\{x\in\mathbb R^n:\|x\|\le1\}$ be the closed unit disk and $S^{n-1}=\{x\in\mathbb R^n:\|x\|=1\}$ its boundary sphere. Then the [quotient space](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md) $D^n/S^{n-1}$, in which $S^{n-1}$ is collapsed to a single point, is [homeomorphic](../../../topological-spaces/homeomorphism.md) to the [unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md) $S^n\subset\mathbb R^{n+1}$.

More generally, let $E$ be a nonzero finite-dimensional real normed space and $V$ a real inner product space with $\dim V=\dim E+1$. Let $D$ be the closed unit ball of $E$ and $S$ its set of vectors of norm $1$. Then the quotient space $D/S$, in which $S$ is collapsed to a single point, is homeomorphic to the unit sphere of $V$.

## Proof sketch

The map $x\mapsto x/\sqrt{1-\|x\|^2}$ is a homeomorphism from the open unit ball of $E$ to $E$. Extended by the value $\infty$ on $S$, it is a continuous map from $D$ to the [one-point compactification](../../../compactness/one-point-compactification/open-sets-after-adjoining-infinity.md) $E\cup\{\infty\}$, because its norm tends to infinity as $\|x\|\to1$. It is surjective, since $S$ is not empty for $E\ne0$, and the points of $S$ are the only ones that it identifies. As $D$ is compact and $E\cup\{\infty\}$ is Hausdorff, it induces a homeomorphism from $D/S$ to $E\cup\{\infty\}$.

Choose a unit vector $p$ of $V$. The space $E$ is linearly isomorphic to the hyperplane $p^\perp$, and a linear isomorphism extends to a homeomorphism of the one-point compactifications. The inverse of stereographic projection from $p$ extends to a homeomorphism from $p^\perp\cup\{\infty\}$ to the unit sphere of $V$ that sends $\infty$ to $p$.

## Sources

- Allen Hatcher, *Algebraic Topology*, authors' online edition <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (PDF of 26 October 2022, the text of the 2015 reprinting of the Cambridge University Press edition of 2002, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618): Chapter 0, Example 0.3, p. 6.
