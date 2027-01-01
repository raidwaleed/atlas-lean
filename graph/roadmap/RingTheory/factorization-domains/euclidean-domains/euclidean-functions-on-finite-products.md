# Euclidean functions on finite products of rings

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), which may have zero divisors or only one element, and let $W$ be a well-ordered set. On this page a Euclidean function on $R$ with values in $W$ is a map $\varphi \colon R \setminus \{0\} \to W$ such that for all $a, b \in R$ with $b \ne 0$ there is a $q \in R$ with $a - bq = 0$ or $\varphi(a - bq) < \varphi(b)$. It is not assumed that $\varphi(ab) \ge \varphi(a)$.

Let $k \ge 1$, and for $i = 1, \dots, k$ let $R_i$ be a commutative ring with identity that has a Euclidean function $\varphi_i$ with values in a well-ordered set $W_i$. Let $W_i'$ be the well-ordered set that arises from $W_i$ by adding a new largest element $\infty$, and put $\varphi_i(0) = \infty$. Order the product $W_1' \times \dots \times W_k'$ lexicographically, so that two different tuples are compared at the first place at which they differ.

Then the [product ring](../../commutative-rings/minimal-primes-and-total-fractions/finite-products-of-rings.md) $R_1 \times \dots \times R_k$ has the Euclidean function

$$
\varphi(b_1, \dots, b_k) = \bigl( \varphi_1(b_1), \dots, \varphi_k(b_k) \bigr), \qquad (b_1, \dots, b_k) \ne 0,
$$

with values in this lexicographically ordered set, which is well-ordered.

## Expansion

A lexicographic product of finitely many well-ordered sets is well-ordered. Let $a$ and $b \ne 0$ be elements of the product. If $a$ is a multiple of $b$, there is a $q$ with $a - bq = 0$. Otherwise choose $q$ place by place. At a place $i$ where $a_i = b_i c_i$ for some $c_i \in R_i$, put $q_i = c_i - 1$, so that $a_i - b_i q_i = b_i$. At a place $i$ where $a_i$ is not a multiple of $b_i$ and $b_i \ne 0$, choose $q_i$ with $\varphi_i(a_i - b_i q_i) < \varphi_i(b_i)$. At a place $i$ where $b_i = 0$ and $a_i \ne 0$, every $q_i$ gives $a_i - b_i q_i = a_i$, and $\varphi_i(a_i) < \infty = \varphi_i(b_i)$. So at no place the value becomes larger, and at least one place is of the second or the third kind, where it becomes smaller. Hence $a - bq$ is not $0$ and $\varphi(a - bq) < \varphi(b)$ in the lexicographic order. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Samuel's article for Euclidean functions on a product of finitely many rings, compare the definition and the function on the product with it and give the place.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finite products of commutative rings](../../commutative-rings/minimal-primes-and-total-fractions/finite-products-of-rings.md)

## Proof depends on

None.

## Related topics

- [A natural-number Euclidean function on an integral domain](euclidean-division.md)
- [Ordinal-valued Euclidean norm](minimal-euclidean-norms-and-their-order-types/ordinal-valued-euclidean-norm.md)

## Sources

- P. Samuel, "About Euclidean rings", *Journal of Algebra* 19 (1971), 282–301 (not read; unverified).
