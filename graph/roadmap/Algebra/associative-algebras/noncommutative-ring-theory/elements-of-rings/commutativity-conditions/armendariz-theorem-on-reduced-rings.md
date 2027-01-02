# Armendariz's theorem on reduced rings

Let $R$ be a [ring with identity](../../../../rings-and-fields/ring-with-identity.md), not necessarily commutative, and let $R[X]$ be the [polynomial ring](../../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) in one variable $X$ that commutes with the elements of $R$. The ring $R$ is called an Armendariz ring if for all polynomials $f = \sum_{i=0}^{m} a_i X^i$ and $g = \sum_{j=0}^{n} b_j X^j$ in $R[X]$ with $fg = 0$ one has $a_i b_j = 0$ for all $i$ and $j$.

If $a^2 = 0$ implies $a = 0$ for all $a \in R$, then $R$ is an Armendariz ring.

## Expansion

Under the hypothesis $ab = 0$ implies $ba = 0$, because $(ba)^2 = b(ab)a = 0$. Let $fg = 0$, and put $a_i = 0$ for $i > m$ and $b_j = 0$ for $j > n$. One shows $a_i b_j = 0$ by induction on $s = i + j$. Let $s \ge 0$, and suppose that $a_i b_j = 0$ whenever $i + j < s$; then also $b_j a_i = 0$ for these $i$ and $j$. The coefficient of $X^s$ in $fg$ gives $a_0 b_s + a_1 b_{s-1} + \dots + a_s b_0 = 0$. Suppose that the terms $a_i b_{s-i}$ with $i < k$ are already known to be zero, where $0 \le k \le s$. Multiply the equation by $a_k$ from the right. For $i > k$ one has $b_{s-i} a_k = 0$, because $(s - i) + k < s$. So $a_k b_{s-k} a_k = 0$. Hence $(a_k b_{s-k})^2 = 0$, and $a_k b_{s-k} = 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Armendariz for the lemma on the coefficients of two polynomials with product zero over a reduced ring, compare the statement with it and give the place.

## Depends on

- [Ring with identity](../../../../rings-and-fields/ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Reduced, reversible and semicommutative rings](reduced-reversible-and-semicommutative-rings.md), for the first step

## Related topics

- [Polynomial and scalar annihilators in one variable](../../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/mccoy-in-one-variable.md)

## Sources

- E. P. Armendariz, "A note on extensions of Baer and P.P.-rings", *Journal of the Australian Mathematical Society* 18 (1974), 470–473 (not read; unverified).
