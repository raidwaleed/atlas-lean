# Subdirectly irreducible abelian groups

An [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $A$, written additively, is regarded as an algebra with the operations $+$, $-$ and $0$. So $A$ is [subdirectly irreducible](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirectly-irreducible-algebras.md) if and only if, among the subgroups of $A$ different from $\{0\}$, there is a least one. The group with one element is not subdirectly irreducible.

For a prime $p$ the Prüfer group $\mathbb{Z}(p^\infty)$ is the group $\mathbb{Z}[1/p] / \mathbb{Z}$, where $\mathbb{Z}[1/p]$ is the group of all rational numbers $m / p^k$ with $m \in \mathbb{Z}$ and $k \ge 0$.

An abelian group $A$ is subdirectly irreducible if and only if there is a prime $p$ such that $A$ is isomorphic to $\mathbb{Z} / p^n \mathbb{Z}$ for an integer $n \ge 1$ or to $\mathbb{Z}(p^\infty)$.

## Expansion

The congruences of $A$ correspond to its subgroups, by the class of $0$. Let $M$ be the least subgroup different from $\{0\}$. It has no subgroups except $\{0\}$ and itself, so its order is a prime $p$. Every cyclic subgroup $\langle x \rangle$ with $x \ne 0$ contains $M$. Since the infinite cyclic group has no least nonzero subgroup, $x$ has finite order, and since $M$ is the only subgroup of prime order, this order is a power of $p$. Also, $M$ consists of all $x \in A$ with $px = 0$. So every finitely generated subgroup of $A$ is a finite $p$-group with at most $p$ elements killed by $p$, and it is cyclic. If $A$ is finite, this applies to $A$ itself. Any two finite subgroups of $A$ lie in a common finite cyclic subgroup, so one of them contains the other, because their orders are powers of $p$. If their orders were bounded, a largest one would contain every element of $A$. So if $A$ is infinite, then for each $n \ge 1$ it has exactly one subgroup $C_n$ of order $p^n$, this subgroup is cyclic, $C_n \subseteq C_{n + 1}$, and $A$ is the union of all $C_n$. One chooses generators $c_n$ of $C_n$ with $p c_{n + 1} = c_n$, and mapping the class of $1 / p^n$ to $c_n$ defines an isomorphism from $\mathbb{Z}(p^\infty)$ to $A$. Conversely, in each of the groups in the statement every subgroup different from $\{0\}$ contains the only subgroup of order $p$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Burris and Sankappanavar for the subdirectly irreducible abelian groups, compare the statement and the convention on the group with one element with it and give the place.

## Depends on

- [Quasicyclic group](../../../../GroupTheory/subgroup-embedding/subgroup-lattices-of-chernikov-groups/is-quasicyclic.md), for the Prüfer groups
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Subdirectly irreducible algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirectly-irreducible-algebras.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)

## Proof depends on

- [A finite abelian `p`-group with at most `p` elements of order dividing `p` is cyclic](../../../../GroupTheory/abelian-groups/is-add-cyclic-of-nat-card-torsion-by-pri.md)
- [An abelian group is simple exactly when its order is prime](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/a-simple-abelian-group-has-prime-order.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md)
- [Congruences of an algebra](../../../algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md)

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981 (not read; unverified).
- L. Fuchs, *Infinite Abelian Groups*, Volume I, Pure and Applied Mathematics 36, Academic Press, 1970 (not read; unverified).
