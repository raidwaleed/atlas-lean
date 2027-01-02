# Soluble groups with the minimal condition on subgroups

Let $G$ be a [soluble group](../../soluble-finite-groups/solvable-group.md). Then $G$ satisfies the [minimal condition on subgroups](../../profinite-and-topological-groups/finite-images-of-minimax-groups/has-min-condition.md), that is, every nonempty set of subgroups of $G$ has a minimal element, if and only if $G$ has a [normal subgroup](../../group-basics/normal-subgroup.md) of finite index that is isomorphic to a direct product of finitely many [quasicyclic groups](../../subgroup-embedding/subgroup-lattices-of-chernikov-groups/is-quasicyclic.md).

The number of factors may be $0$, and then $G$ is finite.

So a soluble group satisfies the minimal condition on subgroups if and only if it is a [Chernikov group](../../subgroup-embedding/subgroup-lattices-of-chernikov-groups/is-chernikov.md).

## Expansion

One direction holds because finite groups and quasicyclic groups satisfy the minimal condition, and so does an extension of two groups that satisfy it. Conversely, let $G$ satisfy the minimal condition. Then $G$ has a least subgroup $R$ of finite index. It is normal in $G$, and it has no proper subgroup of finite index. It is enough to show that $R$ is abelian, because then the structure of the abelian groups with the minimal condition gives the claim. Use induction on the derived length of $R$. If $R \ne 1$, let $A$ be the last term different from $1$ of the derived series of $R$. By induction $R/A$ is abelian, so it is a direct product of finitely many quasicyclic groups. By the structure of the abelian groups with the minimal condition every element of $A$ has finite order, and for each $n \ge 1$ the group $A$ has only finitely many elements $a$ with $a^n = 1$. So each element of $A$ has finitely many conjugates in $R$, its centralizer has finite index in $R$, and $A$ lies in the centre of $R$. Let $x, y \in R$. Since $R/A$ is a product of quasicyclic groups, there are an integer $m \ge 1$ with $x^m \in A$ and an element $z \in R$ with $z^m \in yA$. Then the commutator of $x$ and $y$ is equal to that of $x$ and $z^m$, and so to that of $x^m$ and $z$, which is $1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Robinson's book for the theorem of Chernikov on soluble groups with the minimal condition, compare the statement with it and give the place.

## Depends on

- [Solvable group](../../soluble-finite-groups/solvable-group.md)
- [Minimal condition on subgroups](../../profinite-and-topological-groups/finite-images-of-minimax-groups/has-min-condition.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Quasicyclic group](../../subgroup-embedding/subgroup-lattices-of-chernikov-groups/is-quasicyclic.md)
- [Chernikov group](../../subgroup-embedding/subgroup-lattices-of-chernikov-groups/is-chernikov.md)

## Proof depends on

- [Abelian groups with the minimal condition on subgroups](abelian-groups-with-the-minimal-condition.md)
- [Derived series](../../soluble-finite-groups/derived-series-and-solvability/derived-series.md)
- [Derived length of a solvable group](../../soluble-finite-groups/derived-series-and-solvability/derived-length.md)
- [Terms of the derived series are characteristic](../../soluble-finite-groups/derived-series-and-solvability/terms-of-the-derived-series-are-characteristic.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md), for the action of $R$ on itself by conjugation

## Sources

- Derek J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics 80, Springer-Verlag, second edition, 1996 (not read; unverified).
