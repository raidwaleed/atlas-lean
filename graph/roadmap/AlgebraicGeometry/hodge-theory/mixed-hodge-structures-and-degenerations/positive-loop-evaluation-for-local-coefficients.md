# Positive loop evaluation for local coefficients

Let $B$ be the unit circle or the punctured unit disc. Fix $t\in B$ and let $\mathcal L$ be a local system of rational vector spaces with fibre $V$ there. Let $T$ be transport along $\gamma(s)=t\exp(2\pi i s)$ for $0\le s\le 1$.

Evaluation at $t$ identifies $H^0(B;\mathcal L)$ with $\ker(T-I)$. Evaluation of a singular one-cocycle on $\gamma$, followed by reduction modulo $(T-I)V$, identifies $H^1(B;\mathcal L)$ with $V/(T-I)V$. All higher cohomology vanishes. These identifications are natural in the local system.

## Depends on

- [The unit circle](../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)
- [The punctured disc](../limiting-hodge-structures/punctured-disk.md)
- [Local coefficient systems](../../../Topology/algebraic-topology/homology-cohomology/local-coefficients.md)
- [Singular cohomology with local coefficients](../../../Topology/algebraic-topology/homology-cohomology/cohomology-with-local-coefficients.md), with values at the first vertex.
- [Kernel of a linear map](../../../Algebra/modules/kernel-linear-map.md)
- [Range of a linear map](../../../Algebra/modules/range-linear-map.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [The normalized exponential cover](../limiting-hodge-structures/exponential-cover.md) and [positive deck translation](../limiting-hodge-structures/deck.md), restricting to a horizontal line for the circle after rescaling its radius.
- [The upper half-plane](../limiting-hodge-structures/upper-half-plane.md)
- [Simply connected spaces](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Locally path-connected spaces](../../../Topology/general-topology/connectedness/locally-path-connected-spaces/a-basis-of-path-connected-neighbourhoods.md)
- [Convexity of the standard simplex](../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/convex-range-weights.md), so straight segments contract it and its intersections with open balls.
- Lifting a simplex to a covering with a prescribed initial vertex (Mathlib, `IsCoveringMap.existsUnique_continuousMap_lifts`).
- [Singular chains and their face differential](../../../Topology/algebraic-topology/homology-cohomology/singular-chain-complex-functor.md)
- [Ordinary singular cochains](../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-coefficients.md)

## Expansion

On the cover use parallel transport from a lift of $t$ to trivialize the system. If $g$ is positive deck translation, the cochains downstairs identify with the kernel of $D=g^*-T^{-1}$ on ordinary $V$-valued cochains upstairs. Solve $Db=c$ in both directions on each orbit of simplices. For a one-cocycle with primitive $b$ upstairs, compare $Db$ with the value of the cocycle on the lifted positive loop.

## Sources

- The statement and argument are derived here.
