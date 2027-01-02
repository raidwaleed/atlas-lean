# Ihara's theorem for the special linear group of degree two over a local field

Let $K$ be a nonarchimedean local field: a field that is complete for a discrete valuation and has a finite residue field, for example the field $\mathbb{Q}_p$ of $p$-adic numbers for a prime $p$ or a finite extension of it. Give the group $\mathrm{SL}_2(K)$ of $2 \times 2$ matrices with determinant $1$ the topology of a subspace of $K^4$.

Let $\Gamma$ be a subgroup of $\mathrm{SL}_2(K)$ that is discrete, that is, the subspace topology of $\Gamma$ is the discrete topology, and torsion-free, that is, the identity is its only element of finite order. Then $\Gamma$ is a free group, where the trivial group counts as the free group on the empty set.

## Expansion

The group $\mathrm{SL}_2(K)$ acts on the Bruhat–Tits tree, whose vertices are the classes of lattices in $K^2$ up to scalar factors. An element of determinant $1$ that fixes the class of a lattice maps the lattice to itself. So the stabiliser of a vertex is a conjugate, in $\mathrm{GL}_2(K)$, of the compact group $\mathrm{SL}_2(\mathcal{O})$, where $\mathcal{O}$ is the ring of integers of $K$. A discrete subgroup meets a compact group in a finite group, and a finite subgroup of the torsion-free group $\Gamma$ is trivial. Hence only the identity of $\Gamma$ fixes a vertex. A matrix of determinant $1$ never exchanges two adjacent vertices, because the valuation of its determinant would be odd. So $\Gamma$ acts freely on a tree, and a group that acts freely on a tree is free. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ihara's article for the structure of torsion-free discrete subgroups, and in Serre's book for the proof by the action on the tree; compare the assumptions on the field and on the group with them and give the places.

## Depends on

- [Free group](../free-group.md)
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [A group is free if and only if it acts freely on a tree](free-groups-are-the-groups-acting-freely-on-trees.md)
- [Free action of a group on a graph](free-action-on-a-graph.md)
- [Tree](../../../AlgebraicGeometry/nonarchimedean-geometry/bruhat-tits-trees-and-p-adic-uniformization/bruhat-tits-tree/tree.md), the Bruhat–Tits tree
- [Act](../../../AlgebraicGeometry/nonarchimedean-geometry/bruhat-tits-trees-and-p-adic-uniformization/lattice-vertex/act.md), the action on its vertices
- [Act std Vertex eq iff](../../../AlgebraicGeometry/nonarchimedean-geometry/bruhat-tits-trees-and-p-adic-uniformization/lattice-vertex/act-std-vertex-eq-iff.md), the stabiliser of one vertex
- [Closed balls around zero are compact](../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/compact-valuation-balls-in-a-local-field/closed-balls-around-zero-are-compact.md)

## Sources

- Y. Ihara, *On discrete subgroups of the two by two projective linear group over p-adic fields*, Journal of the Mathematical Society of Japan 18 (1966), 219–235 (not read; unverified).
- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7) (not read; unverified).
