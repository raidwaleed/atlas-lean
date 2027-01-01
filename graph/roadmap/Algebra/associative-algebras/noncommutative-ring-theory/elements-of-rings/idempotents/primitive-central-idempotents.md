# Decompositions of the identity into primitive central idempotents

Let $R$ be an associative [ring with identity](../../../../rings-and-fields/ring-with-identity.md), not necessarily commutative. A central idempotent of $R$ is an [idempotent](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md) $c$ with $cr = rc$ for all $r \in R$. It is called primitive if $c \ne 0$ and $c$ is not the sum of two nonzero central idempotents $c'$ and $c''$ with $c'c'' = 0$.

Suppose that $1 = e_1 + \dots + e_n$, where $n \ge 0$ and $e_1, \dots, e_n$ are primitive central idempotents with $e_i e_j = 0$ for $i \ne j$. Then for every central idempotent $c$ of $R$ there is exactly one subset $I$ of $\{1, \dots, n\}$ with

$$
c = \sum_{i \in I} e_i.
$$

Hence $R$ has exactly $2^n$ central idempotents. Moreover, $e_1, \dots, e_n$ are all the primitive central idempotents of $R$, and every other decomposition of $1$ into finitely many primitive central idempotents with pairwise products $0$ has the same members, up to their order.

It is not claimed that such a decomposition of $1$ exists in every ring $R$.

## Expansion

Let $c$ be a central idempotent. For each $i$ the elements $ce_i$ and $(1 - c)e_i$ are central idempotents with the product $0$ and the sum $e_i$. Since $e_i$ is primitive, one of them is $0$, so $ce_i$ is $0$ or $e_i$. As $c = ce_1 + \dots + ce_n$, the element $c$ is the sum of the $e_i$ with $ce_i = e_i$. If $c$ is the sum of the $e_i$ with $i \in I$, then $ce_i = e_i \ne 0$ for $i \in I$ and $ce_i = 0$ for all other $i$, so $I$ is determined by $c$. A sum over a set $I$ with at least two elements is not primitive, because it is the sum of one $e_i$ and of the sum of the others, and the sum over the empty set is $0$. So the primitive central idempotents are $e_1, \dots, e_n$. If $1$ is also the sum of pairwise orthogonal primitive central idempotents, then these are different elements among $e_1, \dots, e_n$, because two equal ones would have the product $0$ and so be $0$, and by the uniqueness of the set $I$ for $c = 1$ all of $e_1, \dots, e_n$ occur. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lam's book for the decomposition of the identity into centrally primitive idempotents and its uniqueness, compare the statement with it and give the place.

## Depends on

- [Ring with identity](../../../../rings-and-fields/ring-with-identity.md)
- [Idempotent element for a multiplication](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)

## Proof depends on

- [The complement of an idempotent](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/complement-of-idempotent.md)

## Related topics

- [A complete family of central idempotents splits a semiring](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/central-idempotents-split-a-semiring.md)

## Sources

- T. Y. Lam, *A First Course in Noncommutative Rings*, second edition, Graduate Texts in Mathematics 131, Springer, 2001 (not read; unverified).
