# Local unitary gauges in the weak Grassmannian union

Fix an integer $r > 0$. Let $V=V_r(\mathbb C^\infty)$ be the space of ordered orthonormal
$r$-frames, and let

$$
BU(r)=\operatorname{Gr}_r(\mathbb C^\infty)
     =\bigcup_{k\ge 0}\operatorname{Gr}_r(\mathbb C^{r+k}).
$$

Use coordinate inclusions and the weak direct-limit topology on both unions: openness
is tested on each finite stage. At a finite stage the frames have their matrix topology
and the planes have the quotient topology for the span map. Write $Q^*$ for the Hermitian
adjoint. The unitary group $U(r)=\{g\in\mathbb C^{r\times r}:g^*g=I_r\}$ has its matrix
topology and acts on $V$ on the right by $Q\mapsto Qg$.

The span projection $p:V\to BU(r)$ is a principal $U(r)$-bundle. It is a quotient map,
and the action is continuous, free and transitive on each fiber. More precisely, let
$J=(j_1,\ldots,j_r)$ be distinct positive coordinate indices in increasing order. For an
$r$-plane $P$ write $\Pi_P$ for orthogonal projection onto $P$ and $e_j$ for the $j$th
coordinate vector. The sets

$$
O_J=\{P:\Pi_Pe_{j_1},\ldots,\Pi_Pe_{j_r}\text{ are linearly independent}\}
$$

form an open cover. Complex Gram–Schmidt in the displayed order gives a continuous section
$s_J:O_J\to V$. The maps

$$
Q\longmapsto\bigl(p(Q),s_J(p(Q))^*Q\bigr),\qquad
(P,g)\longmapsto s_J(P)g
$$

are inverse homeomorphisms between $p^{-1}(O_J)$ and $O_J\times U(r)$ over $O_J$.
They identify change of frame with right multiplication on the second coordinate.

## Depends on

- [The tautological complex bundle in the Grassmannian model](tautological-complex-bundle.md)
- [Unitary frames of a complex vector bundle](unitary-frames.md)
- [A compatible CW exhaustion of stable complex frames](a-compatible-cw-exhaustion-of-stable-complex-frames.md), for the topology of the total space
- [Direct limit of topological spaces](../../../general-topology/direct-limits-of-topological-spaces/space.md)
- [Coinduced topology and the quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Topological group](../../../topological-groups/topological-group.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [Continuity out of a disjoint union](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuity-out-of-a-disjoint-union.md)
- [A set open in an open subspace is open in the whole space](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/open-in-open-subspace-open.md)
- [Product of a quotient map with the identity on a locally compact space](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Expansion

Separate the projection patches and their compatible sections from continuity of the
unitary action and the equivariant product charts in the two weak unions.

## Sources

The chart formulas and the principal-bundle assertion are derived here. For the frame
model and change of frame:

- Stephen A. Mitchell, [*Notes on principal bundles and classifying spaces*](https://sites.math.washington.edu/~mitchell/Notes/prin.pdf), University of Washington, June 2011, §7, p. 16, following Lemma 7.8 (not read; unverified).
- Haynes Miller, *Algebraic Topology II*, MIT OpenCourseWare 18.906, Spring 2020, [Chapter 3](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch3/), §19, pp. 64–65 (not read; unverified).
