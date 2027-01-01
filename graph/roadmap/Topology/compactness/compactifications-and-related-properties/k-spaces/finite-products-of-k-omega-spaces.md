# Finite products of $k_\omega$-spaces

Let $X$ be a Hausdorff topological space. A *$k_\omega$-decomposition* of $X$ is a sequence $K_1 \subseteq K_2 \subseteq \dots$ of compact subsets of $X$, which may be empty, with union $X$, such that a subset $A \subseteq X$ is open in $X$ whenever $A \cap K_n$ is open in the subspace $K_n$ for every $n$. A *$k_\omega$-space* is a Hausdorff space that has a $k_\omega$-decomposition.

Let $X$ and $Y$ be $k_\omega$-spaces with $k_\omega$-decompositions $(K_n)_{n \ge 1}$ and $(L_n)_{n \ge 1}$. Then $X \times Y$ with the product topology is a $k_\omega$-space, and $(K_n \times L_n)_{n \ge 1}$ is a $k_\omega$-decomposition of it. In particular, by induction, the product of finitely many $k_\omega$-spaces, with the product topology, is a $k_\omega$-space.

## Expansion

Let $W \subseteq X \times Y$ meet every $K_n \times L_n$ in an open subset of it, and let $(x, y) \in W$ with $x \in K_m$ and $y \in L_m$. Start with $A_m = \{x\}$ and $B_m = \{y\}$. If compact sets $A_n$ and $B_n$ are given, the tube lemma gives open neighbourhoods of them in $K_{n+1}$ and $L_{n+1}$ whose product lies in $W$. By regularity of the compact Hausdorff spaces $K_{n+1}$ and $L_{n+1}$ there are smaller open neighbourhoods of $A_n$ and $B_n$ whose closures $A_{n+1}$ and $B_{n+1}$ still lie in the first ones. So $A_{n+1}$ and $B_{n+1}$ are compact, $A_{n+1} \times B_{n+1} \subseteq W$, and their interiors in $K_{n+1}$ and $L_{n+1}$ contain $A_n$ and $B_n$. The union $U$ of all $A_n$ meets every $K_j$ in an open subset of $K_j$, so $U$ is open in $X$. In the same way the union $V$ of all $B_n$ is open in $Y$. Then $U \times V$ is an open neighbourhood of $(x, y)$ in $W$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the survey of Franklin and Smith Thomas for the products of $k_\omega$-spaces, and in the article of Milnor for the product of two such limits of compact spaces, compare the statement with them and give the places.

## Depends on

- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Compact space](../../../topological-spaces/compact-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Generalized tube lemma for a product of two compact sets](../../generalized-tube-lemma.md)
- [Tychonoff's theorem](../../tychonoff-theorem.md)
- [Products of Hausdorff spaces are Hausdorff](../../../general-topology/hausdorff-separation/products-hausdorff.md)
- [In a Hausdorff space a compact set and a point outside it have disjoint open neighbourhoods](../../../general-topology/hausdorff-separation/compact-point-separation-hausdorff.md)

## Sources

- S. P. Franklin and B. V. Smith Thomas, *A survey of $k_\omega$-spaces*, Topology Proceedings 2 (1977), 111–124 (not read; unverified).
- J. Milnor, *Construction of universal bundles, I*, Annals of Mathematics 63 (1956), 272–284 (not read; unverified).
