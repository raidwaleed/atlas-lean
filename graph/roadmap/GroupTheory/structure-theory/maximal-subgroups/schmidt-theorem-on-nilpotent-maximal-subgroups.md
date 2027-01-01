# Solubility of finite groups whose maximal subgroups are all nilpotent

A maximal subgroup of a group $G$ is a [subgroup](../../group-basics/subgroup.md) $M \ne G$ such that $M$ and $G$ are the only subgroups of $G$ that contain $M$.

Let $G$ be a finite group in which every maximal subgroup is [nilpotent](../../commutators-and-engel-conditions/nilpotent-group.md). Then $G$ is [soluble](../../soluble-finite-groups/solvable-group.md).

## Expansion

Let $G$ be a counterexample of least order. All proper subgroups of $G$ are nilpotent. The hypothesis passes to quotients of $G$, and extensions of soluble groups by soluble groups are soluble, so $G$ is simple and not abelian. Two different maximal subgroups intersect in $1$. Otherwise choose two of them, $M_1$ and $M_2$, whose intersection $I$ has the largest possible order. By the normalizer condition in the nilpotent groups $M_1$ and $M_2$, the normalizer of $I$ in $G$ meets each of them in a subgroup larger than $I$. This normalizer is a proper subgroup, so it lies in a maximal subgroup, which must be equal to $M_1$ and to $M_2$, a contradiction. Now let $M$ be a maximal subgroup of order $m$ and let $n = |G|$. It is its own normalizer, so its conjugates contain together $n - n/m$ elements different from $1$. This number is at least $n/2$ and less than $n - 1$. So some element different from $1$ lies in a maximal subgroup that is not conjugate to $M$, and the conjugates of that subgroup contain at least $n/2$ further elements different from $1$. These are too many elements. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Schmidt's article for the solubility of a finite group whose proper subgroups are nilpotent, compare the statement with it and give the place.

## Depends on

- [Subgroup](../../group-basics/subgroup.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Solvable group](../../soluble-finite-groups/solvable-group.md)

## Proof depends on

- [Subgroups of nilpotent groups are nilpotent](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/subgroups-of-nilpotent-groups-are-nilpotent.md)
- [Quotients of nilpotent groups are nilpotent](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/quotients-of-nilpotent-groups-are-nilpotent.md)
- [Nilpotent groups are solvable](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/nilpotent-groups-are-solvable.md)
- [Nilpotent groups satisfy the normalizer condition](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/nilpotent-groups-satisfy-the-normalizer-condition.md)
- [An extension of solvable groups is solvable](../../soluble-finite-groups/derived-series-and-solvability/an-extension-of-solvable-groups-is-solvable.md)
- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md)
- [Normalizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [The conjugates of a subgroup correspond to the cosets of its normalizer](../../conjugacy-classes/conjugation-and-the-class-equation/number-of-conjugates-of-a-subgroup.md)
- [Simple group](../../group-basics/simple-group.md)

## Related topics

- [Minimal non-nilpotent subgroup](../../soluble-finite-groups/schmidt-subgroups/is-minimal-non-nilpotent.md)
- [Characterizations of finite nilpotent groups](../../commutators-and-engel-conditions/criteria-for-nilpotency/finite-nilpotent-groups/characterizations-of-finite-nilpotent-groups.md)

## Sources

- O. J. Schmidt, *Über Gruppen, deren sämtliche Teiler spezielle Gruppen sind*, Matematicheskii Sbornik 31 (1924), 366–372 (not read; unverified).
- Bertram Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften 134, Springer-Verlag, 1967 (not read; unverified).
