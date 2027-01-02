# Abelian groups with the minimal condition on subgroups

A group satisfies the [minimal condition on subgroups](../../profinite-and-topological-groups/finite-images-of-minimax-groups/has-min-condition.md) if every nonempty set of its subgroups has a minimal element with respect to inclusion. A [quasicyclic group](../../subgroup-embedding/subgroup-lattices-of-chernikov-groups/is-quasicyclic.md) is an infinite abelian group in which every proper subgroup is finite.

Let $A$ be an [abelian group](../../group-basics/abelian-group.md). Then $A$ satisfies the minimal condition on subgroups if and only if $A$ is isomorphic to a direct sum of finitely many groups, each of which is finite cyclic or quasicyclic.

The number of summands may be $0$, and then $A$ is trivial.

## Expansion

Finite groups and quasicyclic groups satisfy the minimal condition, and so does a group with a normal subgroup $N$ such that $N$ and the quotient by $N$ satisfy it. This gives one direction. Conversely, let $A$, written additively, satisfy the minimal condition. Among the subgroups $nA$ with $n \ge 1$ there is a least one, $D = mA$, and it is divisible, because $kD = kmA = D$ for all $k \ge 1$. A divisible abelian group is injective, so $A = D \oplus F$ with $mF = 0$. The infinite cyclic group and the direct sums of infinitely many nontrivial groups do not satisfy the minimal condition. So every element of $A$ has finite order, and for each prime $p$ there are only finitely many elements $a \in A$ with $pa = 0$, and for almost all $p$ there is only $a = 0$. It follows that $F$ is finite, so it is a direct sum of finite cyclic groups. If $D \ne 0$, choose $s_1 \in D$ of prime order $p$ and then $s_{i+1} \in D$ with $p s_{i+1} = s_i$ for all $i \ge 1$. These elements generate a quasicyclic subgroup of $D$. It is divisible, so it is a direct summand of $D$. Since $A$ contains no direct sum of infinitely many nontrivial groups, after finitely many steps of this kind $D$ is a direct sum of quasicyclic groups. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Robinson's book for the abelian groups with the minimal condition, compare the statement with it and give the place.

## Depends on

- [Abelian group](../../group-basics/abelian-group.md)
- [Minimal condition on subgroups](../../profinite-and-topological-groups/finite-images-of-minimax-groups/has-min-condition.md)
- [Quasicyclic group](../../subgroup-embedding/subgroup-lattices-of-chernikov-groups/is-quasicyclic.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Baer's criterion for injective modules](../../../Algebra/modules/baer-criterion.md)
- [Fundamental theorem of finitely generated abelian groups, invariant factor form](../../abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md)

## Sources

- Derek J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics 80, Springer-Verlag, second edition, 1996 (not read; unverified).
