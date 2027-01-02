# Baer's theorem on finite primitive quotients

Let $G$ be a finite group and let $M$ be a maximal subgroup of $G$: a [subgroup](../../group-basics/subgroup.md) $M \ne G$ such that $M$ and $G$ are the only subgroups of $G$ that contain $M$. Let $K$ be the [normal core](../../group-basics/cosets-index-and-normality/normal-core.md) of $M$ in $G$, the largest normal subgroup of $G$ that is contained in $M$. Put $P = G/K$ and $A = M/K$. Write $C_P(N)$ for the [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) of a subgroup $N$ in $P$.

Then every [minimal normal subgroup](../../periodic-and-locally-finite-groups/centralizer-dimension-of-locally-finite-groups/is-minimal-normal.md) $N$ of $P$ satisfies $P = NA$, and exactly one of the following three cases holds.

1. $P$ has exactly one minimal normal subgroup $N$, and $N$ is abelian. In this case $N \cap A = 1$ and $C_P(N) = N$.
2. $P$ has exactly one minimal normal subgroup $N$, and $N$ is not abelian. In this case $C_P(N) = 1$.
3. $P$ has exactly two minimal normal subgroups $N_1$ and $N_2$, and neither of them is abelian. In this case $N_1 \cap A = N_2 \cap A = 1$, $C_P(N_1) = N_2$ and $C_P(N_2) = N_1$, and the groups $N_1$ and $N_2$ are isomorphic.

## Expansion

The subgroup $A$ is maximal in $P$ and contains no normal subgroup of $P$ except $1$. So $P = NA$ for every minimal normal subgroup $N$. The subgroup $C_P(N) \cap A$ is normalised by $A$ and centralised by $N$, so it is normal in $P$, and therefore it is trivial. If a subgroup $L$ of $C_P(N)$ is a minimal normal subgroup of $P$, then $P = LA$ gives $C_P(N) = L (C_P(N) \cap A) = L$. If $N$ is abelian, this applies to $L = N$. If $N$ is the only minimal normal subgroup and is not abelian, then $C_P(N) = 1$, since otherwise $C_P(N)$ would contain $N$. If $N_1$ and $N_2$ are two different minimal normal subgroups, then they centralise each other, so $C_P(N_1) = N_2$ and $C_P(N_2) = N_1$. This excludes a third one, and it shows that $N_1$ and $N_2$ have trivial centres. Both are then isomorphic to $N_1 N_2 \cap A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Baer's article for the three types of finite primitive groups, compare the statement with it and give the place.

## Depends on

- [Subgroup](../../group-basics/subgroup.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Normal core of a subgroup](../../group-basics/cosets-index-and-normality/normal-core.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [Minimal normal subgroups](../../periodic-and-locally-finite-groups/centralizer-dimension-of-locally-finite-groups/is-minimal-normal.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Proof depends on

- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md)
- [Existence of minimal normal subgroups inside a normal subgroup](../../soluble-finite-groups/fitting-and-frattini-subgroups/existence-of-minimal-normal-subgroups.md)
- [The centralizer of a normal subgroup is normal](../../soluble-finite-groups/fitting-and-frattini-subgroups/centralizer-of-a-normal-subgroup.md)
- [Elements of two normal subgroups with trivial intersection commute](../../group-basics/products-and-standard-examples/commuting-elements-of-disjoint-normal-subgroups.md)
- [Second isomorphism theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md)

## Related topics

- [Primitivity is equivalent to maximality of a point stabilizer](../../permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/maximal-point-stabilizer.md)

## Sources

- Reinhold Baer, *Classes of finite groups and their properties*, Illinois Journal of Mathematics 1 (1957), 115–187 (not read; unverified).
