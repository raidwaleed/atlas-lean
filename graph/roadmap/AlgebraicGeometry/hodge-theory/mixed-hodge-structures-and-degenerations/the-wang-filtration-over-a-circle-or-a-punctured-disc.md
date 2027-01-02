# The Wang filtration over a circle or a punctured disc

Let $p:E\to B$ be a Serre fibration with nonempty fibre $F$ over $t$, where $B$ is the unit circle or the punctured unit disc. Write $V^j=H^j(F;\mathbb Q)$, zero in negative degrees, and let $T_j$ be cohomology transport counterclockwise once around zero. In every integer degree $q$ there is a short exact sequence

$$
0\longrightarrow V^{q-1}/(T_{q-1}-I)V^{q-1}
\xrightarrow{\ \bar w_{q-1}\ } H^q(E;\mathbb Q)
\xrightarrow{\ \rho_q\ } \ker(T_q-I)\longrightarrow 0.
$$

Here $\rho_q$ is restriction to the chosen fibre. The left map identifies the quotient with filtration step one of the cohomological Serre spectral sequence, using evaluation of local coefficient classes on the positive loop to identify column one. Composing it with the quotient map gives the Wang map from $V^{q-1}$. No unipotence is assumed.

## Depends on

- [The unit circle](../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)
- [The punctured disc](../limiting-hodge-structures/punctured-disk.md)
- [Local coefficient systems](../../../Topology/algebraic-topology/homology-cohomology/local-coefficients.md)
- [Singular cohomology with local coefficients](../../../Topology/algebraic-topology/homology-cohomology/cohomology-with-local-coefficients.md), with values at the first vertex.
- [Kernel of a linear map](../../../Algebra/modules/kernel-linear-map.md)
- [Range of a linear map](../../../Algebra/modules/range-linear-map.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Serre fibrations](../../../Topology/algebraic-topology/homotopy-theory/serre-fibration.md)
- [Singular cohomology with coefficients](../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-coefficients.md)
- [Fibre monodromy](../../../Topology/algebraic-topology/spectral-sequences/local-coefficient-monodromy.md), using the covariant cohomology system.
- [Exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Cohomological Serre spectral sequence](../../../Topology/algebraic-topology/spectral-sequences/cohomological-serre-spectral-sequence.md)

## Proof depends on

- [Positive loop evaluation for local coefficients](positive-loop-evaluation-for-local-coefficients.md)
- [CW complexes](../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md)
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)
- [The cohomological Serre theorem](../../../Topology/algebraic-topology/spectral-sequences/cohomological-serre-spectral-sequence.md), including its filtration and fibre edge.

## Expansion

Choose a CW structure with $t$ a vertex. Only columns zero and one can be nonzero from the second page onwards. Check both incoming and outgoing differentials. Over the punctured disc, explain why step two vanishes even when the chosen CW structure has two-cells. Use the edge map rather than choosing a splitting.

## Sources

- The statement and argument are derived here.
