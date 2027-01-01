# Torsion and distributivity in lattice-ordered groups

A *lattice-ordered group* is a [group](../group-basics/group.md) $G$, not necessarily abelian, with a partial order $\le$ with which it is a [lattice](../../Order/lattices-boolean-algebras/lattice-order.md) and for which $a \le b$ implies $cad \le cbd$ for all $a, b, c, d \in G$. The group may be trivial.

Let $G$ be a lattice-ordered group. Then $G$ is torsion-free, that is, $g^n = 1$ with $g \in G$ and an integer $n \ge 1$ implies $g = 1$. Moreover, the lattice $G$ is [distributive](../../Order/lattices-boolean-algebras/distributive-lattice.md).

## Expansion

Multiplication by a fixed element, from the left or from the right, is an automorphism of the ordered set $G$, so it preserves meets and joins, and $a \mapsto a^{-1}$ reverses the order and exchanges meets and joins. Let $g^n = 1$ with $n \ge 1$, and let $h$ be the meet of $1, g, \dots, g^{n-1}$. Then $gh$ is the meet of $g, g^2, \dots, g^n$, and these are the same elements, because $g^n = 1$. So $gh = h$ and $g = 1$. For the second claim let $a, x \in G$. Then $a (a \wedge x)^{-1} x = a (a^{-1} \vee x^{-1}) x = x \vee a$, and hence $x = (a \wedge x) \, a^{-1} (a \vee x)$. So $x$ is determined by $a$, $a \wedge x$ and $a \vee x$. In each of the lattices $M_3$ and $N_5$ there are an element $a$ and two different elements that have the same meet with $a$ and the same join with $a$. So neither of them is a sublattice of $G$, and $G$ is distributive. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Birkhoff's article on lattice-ordered groups for the two properties, compare the definition and the statement with it, in particular whether the groups are assumed to be abelian, and give the places.

## Depends on

- [Group](../group-basics/group.md)
- [Lattice: an ordered set in which every two elements have a join and a meet](../../Order/lattices-boolean-algebras/lattice-order.md)
- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../Order/lattices-boolean-algebras/distributive-lattice.md)

## Proof depends on

- [Left translation preserves binary joins](../../Algebra/ordered-algebraic-structures/ordered-monoids-and-groups/left-translation-preserves-binary-joins/statement.md), for joins and the multiplication from the left
- [A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$](../../Order/lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/a-lattice-is-distributive-exactly-when-it-has-no-sublattice-m3-or-n5.md), for the last step
- [Inversion into the dual order](../../Algebra/ordered-algebraic-structures/ordered-monoids-and-groups/inversion-into-the-dual-order/statement.md), for $a \mapsto a^{-1}$

## Sources

- G. Birkhoff, *Lattice-ordered groups*, Annals of Mathematics (2) 43 (1942), 298–331 (not read; unverified).
- M. R. Darnel, *Theory of Lattice-Ordered Groups*, Marcel Dekker, 1995 (not read; unverified).
