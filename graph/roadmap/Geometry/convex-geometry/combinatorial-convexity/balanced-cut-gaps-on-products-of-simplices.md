# Balanced cut gaps on products of simplices

Let $\mathcal F$ be a finite nonempty family on $d$ labeled copies of the real line. Use either of these conventions:

- For $d\ge 2$, each member has one nonempty compact interval on each line. These are separated $d$-intervals.
- For $d=1$, each member has two nonempty compact intervals on the same line. They may overlap or coincide.

A cut is a point on a specified line. It pierces a member if it belongs to any of that member's intervals on that line, endpoints included. Let $m$ be the number of intervals per member on each line, respectively $1$ or $2$.

Choose coordinates on each line so that all the intervals lie in $(0,1)$. For an integer $k\ge 0$, encode $k$ ordered cuts per line by a point of $(\Delta^k)^d$, where

$$\Delta^k=\left\{(x_0,\ldots,x_k):x_i\ge 0,\ \sum_{i=0}^k x_i=1\right\}.$$

On line $\ell$ the gap lengths are the coordinates $x_{\ell i}$. Set $t_{\ell 0}=0$, $t_{\ell,i+1}=t_{\ell i}+x_{\ell i}$. The cuts are $t_{\ell 1},\ldots,t_{\ell k}$, and gap $i$ is $(t_{\ell i},t_{\ell,i+1})$. A member is missed if no cut pierces it.

Suppose no choice of at most $k$ cuts per line pierces the whole family. Then there is a configuration with all gaps of positive length and nonnegative weights $w_E$ on its missed members $E$, of sum one, such that on every line $\ell$ and in every gap $i$,

$$\sum_{E\text{ missed}} w_E\,\frac{N_{\ell i}(E)}{m}=\frac{1}{k+1}.$$

Here $N_{\ell i}(E)$ counts the intervals of $E$ contained in that gap, with multiplicity. In particular, two intervals in the same gap on one line contribute the full weight of their pair.

## Depends on

- [Nonnegative coordinates with unit sum](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md): each factor parametrizes the gap lengths on one line.

## Proof depends on

- [Self-maps of a product of simplices that preserve the faces are surjective](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/face-preserving-self-maps-are-surjective.md): the uniform gap masses are the target point.
- [Brouwer's fixed-point theorem for products of simplices](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-pi.md): the fixed point in the projection argument for this target.
- [The convex projection is $1$-Lipschitz](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md): continuity of the projected map.
- [Variational inequality for the convex projection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-variational.md): the displacement at a fixed point on a face.

## Expansion

Separate the continuous weights on missed members from the uniform marginal condition on all the gaps.

## Sources

- G. Tardos, *Transversals of 2-intervals, a topological approach*, *Combinatorica* 15(1) (1995), 123–134, Theorem 1.2 (not read; unverified), for the separated two-line problem and its topological approach. The balanced gap statement is derived here.
