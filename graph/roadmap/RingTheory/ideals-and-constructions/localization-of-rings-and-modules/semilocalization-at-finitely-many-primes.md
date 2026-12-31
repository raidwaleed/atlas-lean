# Maximal ideals of the semilocalization of a commutative ring at finitely many prime ideals

Let $R$ be a commutative ring with identity, let $r \ge 1$, let $\mathfrak p_1, \dots, \mathfrak p_r$ be prime ideals of $R$, and let

$$S = R \setminus (\mathfrak p_1 \cup \cdots \cup \mathfrak p_r).$$

Then $S$ contains $1$ and is closed under multiplication. The maximal ideals of the [localization](../../../Algebra/modules/module-localization.md) $S^{-1}R$ are exactly the extended ideals $\mathfrak p_i S^{-1}R$ for which $\mathfrak p_i$ is maximal under inclusion in the set $\{\mathfrak p_1, \dots, \mathfrak p_r\}$, and different such ideals $\mathfrak p_i$ have different extensions. In particular $S^{-1}R$ is a nonzero ring with at most $r$ maximal ideals.

## Expansion

The prime ideals of $S^{-1}R$ correspond, with their inclusions, to the prime ideals of $R$ that do not meet $S$, that is, that lie in $\mathfrak p_1 \cup \cdots \cup \mathfrak p_r$. By prime avoidance these are the prime ideals that lie in some $\mathfrak p_i$, and the maximal ones among them are the maximal members of $\{\mathfrak p_1, \dots, \mathfrak p_r\}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Bourbaki's book for the ring of fractions defined by the complement of a finite union of prime ideals, compare the statement with it and give the place.

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md), for the module $R$
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Extension and contraction of ideals along a ring homomorphism](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Proof depends on

- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Prime avoidance](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-avoidance.md)
- [Every maximal ideal of a commutative ring is prime](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md)
- [Every proper ideal of a commutative ring lies in a maximal ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md)

## Sources

- N. Bourbaki, *Commutative Algebra, Chapters 1–7*, Springer, 1989 (not read; unverified).
