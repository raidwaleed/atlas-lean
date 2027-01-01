# Maximal subgroups and divisible abelian groups

A maximal subgroup of a group $A$ is a [subgroup](../../group-basics/subgroup.md) $M \ne A$ such that $M$ and $A$ are the only subgroups of $A$ that contain $M$. An [abelian group](../../group-basics/abelian-group.md) $A$, written additively, is *divisible* if for every $a \in A$ and every integer $n \ge 1$ there is an element $b \in A$ with $nb = a$.

Let $A$ be a divisible abelian group. Then $A$ has no maximal subgroup.

## Expansion

Suppose that $M$ is a maximal subgroup of $A$. Then the quotient $A/M$ is a simple abelian group, so it has prime order $p$, and $p$ times any element of $A/M$ is $0$. Every element of $A$ has the form $pb$ with $b \in A$, so every element of $A/M$ is $0$. This contradicts $M \ne A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fuchs's book for the maximal subgroups of a divisible abelian group, compare the statement and the definition of a divisible group with it and give the place.

## Depends on

- [Abelian group](../../group-basics/abelian-group.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

- [The converse criterion for abelian groups](../../group-basics/coset-spaces-and-quotient-groups/quotient-by-a-maximal-subgroup-simple-if-normal/the-converse-criterion-for-abelian-groups.md)
- [An abelian group is simple exactly when its order is prime](../../soluble-finite-groups/derived-series-and-solvability/a-simple-abelian-group-has-prime-order.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md)

## Sources

- László Fuchs, *Infinite Abelian Groups*, Volume I, Pure and Applied Mathematics 36, Academic Press, 1970 (not read; unverified).
