# Landau's criterion for quotients of products of factorials of linear forms

Let $r \ge 1$, $a \ge 0$ and $b \ge 0$ be integers, and let $u_1, \dots, u_a$ and $v_1, \dots, v_b$ be linear forms in $r$ variables whose coefficients are nonnegative integers. Forms with different indices may be equal. For a real number $y$ let $\lfloor y \rfloor$ be the largest integer that is at most $y$. The following two conditions are equivalent.

1. For all $n \in \mathbb{Z}^r$ with nonnegative coordinates the quotient

    $$\frac{u_1(n)! \cdots u_a(n)!}{v_1(n)! \cdots v_b(n)!}$$

    is an integer.
2. For all $x \in [0, 1]^r$

    $$\sum_{i=1}^{a} \lfloor u_i(x) \rfloor \ge \sum_{j=1}^{b} \lfloor v_j(x) \rfloor.$$

Empty products are $1$ and empty sums are $0$.

## Expansion

Let $F(x)$ be the left-hand side minus the right-hand side of the inequality in condition 2, for $x \in \mathbb{R}^r$ with nonnegative coordinates. By Legendre's formula for factorials the exponent of a prime $p$ in the quotient is the sum of $F(n/p^k)$ over all $k \ge 1$. Suppose that condition 2 holds. Write $x = y + z$, where $y \in [0, 1)^r$ and $z$ has nonnegative integers as coordinates. Then $F(x) = F(y) + F(z)$, and $F(z)$ is a sum of values of $F$ at unit vectors, so $F(x) \ge 0$. So all exponents are nonnegative. Conversely, suppose that $F(x) < 0$ for some $x \in [0, 1]^r$. For a prime $p$ let $n$ be the vector with the coordinates $\lceil p x_t \rceil$, the least integers that are at least $p x_t$. The coordinates of $n/p$ are at least those of $x$ and tend to them as $p$ grows, so $F(n/p) = F(x)$ if $p$ is large. The coordinates of $n/p^k$ with $k \ge 2$ are at most $1/p$, so $F(n/p^k) = 0$ if $p$ is large. So the exponent of a large prime $p$ in the quotient is $F(x) < 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Landau's article for the condition for the divisibility of products of factorials of linear forms, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Integral factorial ratio](is-integral-factorial-ratio.md)
- [Characterization of integral factorial ratios](is-integral-factorial-ratio-iff.md)

## Sources

- E. Landau, *Sur les conditions de divisibilité d'un produit de factorielles par un autre*, Nouvelles annales de mathématiques (3) 19 (1900), 344–362 (not read; unverified).
