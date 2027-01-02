# Zariski–Samuel structure theorem for principal ideal rings

A commutative ring with identity is a [principal ideal ring](../../principal-ideal-ring.md) if and only if it is isomorphic to a [finite product](../../../commutative-rings/minimal-primes-and-total-fractions/finite-products-of-rings.md) of rings each of which is a principal ideal domain or a [special principal ideal ring](special-principal-ideal-rings.md). Here fields count as principal ideal domains, and the zero ring is the empty product.

## Expansion

Let $R$ be a principal ideal ring, and let $P = (p) \subsetneq Q = (q)$ be prime ideals. Then $p = qa$ with $a \in P$, because $q \notin P$. So $p = pqb$ for some $b \in R$, and $p (1 - qb) = 0$ with $1 - qb \notin Q$. This has two consequences: $P$ is contained in every prime ideal that is contained in $Q$, and $p$ is killed by an element outside $Q$. By the first one, no maximal ideal contains two different minimal prime ideals. The ring $R$ is Noetherian, so it has finitely many minimal prime ideals $P_1, \dots, P_n$, and some power $k \ge 1$ of their intersection is zero. The ideals $P_i^k$ are pairwise comaximal, and their intersection is zero. By the Chinese remainder theorem $R$ is isomorphic to the product of the rings $A_i = R / P_i^k$. In $A = A_i$ the image $P$ of $P_i$ is nilpotent, so it is contained in every prime ideal. If $P$ is maximal, then $A$ is a special principal ideal ring. If not, then every maximal ideal of $A$ strictly contains $P$, and by the second consequence the annihilator of a generator of $P$ lies in no maximal ideal. So $P = 0$, and $A$ is a principal ideal domain. For the converse, every ideal of a finite product is a product of ideals of the factors. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the first volume of Zariski and Samuel for the structure theorem on principal ideal rings, compare the statement and the definition of a special principal ideal ring with it and give the place.

## Depends on

- [Principal ideal ring and principal ideal domain](../../principal-ideal-ring.md)
- [Special principal ideal rings and their ideals](special-principal-ideal-rings.md)
- [Finite products of commutative rings](../../../commutative-rings/minimal-primes-and-total-fractions/finite-products-of-rings.md)

## Proof depends on

- [Finiteness of the minimal prime ideals](../../../noetherian-and-artinian-rings/finitely-many-minimal-points-of-a-noetherian-pri/finiteness-of-the-minimal-prime-ideals.md)
- [One power annihilates the whole nilradical](../../../noetherian-and-artinian-rings/nilpotence-of-the-nilradical-in-noetherian-rings/one-power-annihilates-the-whole-nilradical.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Chinese remainder theorem for pairwise comaximal ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)
- [A minimal prime inside a given prime](../../../commutative-rings/a-minimal-prime-inside-a-given-prime.md)
- [The nilradical of a commutative ring is the intersection of its prime ideals](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md)
- [Every proper ideal of a commutative ring lies in a maximal ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md)

## Related topics

- [Structure theorem: an Artinian ring is a finite product of Artinian local rings](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-product-of-local-rings.md)

## Sources

- O. Zariski and P. Samuel, *Commutative Algebra*, Volume I, Van Nostrand, 1958 (not read; unverified).
- T. W. Hungerford, On the structure of principal ideal rings, *Pacific Journal of Mathematics* 25 (1968), 543–547 (not read; unverified).
