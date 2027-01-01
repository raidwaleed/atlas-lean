# Homology groups of spheres

Let $n \ge 0$ and let $S^n = \{x \in \mathbb{R}^{n+1} : x_1^2 + \cdots + x_{n+1}^2 = 1\}$ with the [subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md). For $n \ge 1$ the [singular homology groups](../hurewicz-theorem/integral-homology.md) with integer coefficients are $H_k(S^n) \cong \mathbb{Z}$ for $k = 0$ and $k = n$, and $H_k(S^n) = 0$ for all other $k$. For $n = 0$, $H_0(S^0) \cong \mathbb{Z} \oplus \mathbb{Z}$ and $H_k(S^0) = 0$ for $k \neq 0$. Here $k$ runs through the integers $k \ge 0$.

## Proof sketch

Since $S^0$ is two points, the case $n = 0$ follows from the decomposition of homology over path components, given by the maps that their inclusions induce, and the [homology of a one-point space](homology-of-point.md). For $n \ge 1$, induct using the [Mayer–Vietoris sequence](../mayer-vietoris.md) for the open sets $U, V$ obtained by deleting the north and south poles. Each is homeomorphic to $\mathbb{R}^n$ by stereographic projection, which carries $U \cap V$ onto $\mathbb{R}^n \setminus \{0\}$, and hence [contractible](../../homotopy-theory/contractibility-and-local-contractibility/contractibility-along-a-homeomorphism.md), and $U \cap V$ deformation retracts onto the equator $S^{n-1}$. [Functoriality](../singular-homology-functor.md) and [homotopy invariance](homology-homotopy-invariance.md) therefore give the homology of a point for $U$ and $V$ and that of $S^{n-1}$ for $U \cap V$; see [A homotopy equivalence between topological spaces induces isomorphisms on all singular homology groups](homotopy-equivalence-homology-isomorphism.md). Exactness then gives $H_k(S^n) \cong H_{k-1}(S^{n-1})$ for $k \ge 2$. Degrees $0$ and $1$ follow from the [computation of $H_0$](h0-path-connected.md) through path components.

## Remarks

The source's claims beyond the statement above. Singular homology in negative degrees is $0$, so $H_k(S^n) = 0$ for $k < 0$.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
