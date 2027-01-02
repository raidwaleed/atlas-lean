# Optimal finite testing and the exact defect of spaced remainders

Fix a prime $p$, an integer $n\ge1$ and an integer $0\le j < p$. Put $R=\mathbb Z/p^n\mathbb Z$. Define the ideal

$$
Q_{n,j}=\{f\in\mathbb Z[X]:p^n\mid f(j+pt)\text{ for every }t\in\mathbb Z\}.
$$

For $i\ge0$ put $e_i=i+v_p(i!)=v_p((pi)!)$, where $v_p$ counts factors of $p$ in a positive integer. Let $b$ be the least $i$ with $e_i\ge n$. Here $0!=1$ and $1\le b\le n$.

For any integer $k\ge1$, let $r_k(f)$ be the remainder of $f\in\mathbb Z[X]$ on division by the monic polynomial

$$
G_k(X-j)=\prod_{h=0}^{k-1}(X-j-hp).
$$

Thus $f=qG_k(X-j)+r_k(f)$ with $q,r_k(f)\in\mathbb Z[X]$ and either $r_k(f)=0$ or $\deg r_k(f) < k$.

Taking the remainder preserves membership in $Q_{n,j}$ for every $k\ge1$: if $f\in Q_{n,j}$, then $r_k(f)\in Q_{n,j}$. At $k=1$ the remainder is the constant $f(j)$.

Preserving all values has a different criterion:

$$
k\ge b\quad\Longleftrightarrow\quad
r_k(f)(j+pt)\equiv f(j+pt)\pmod{p^n}
\quad\text{for every } f\in\mathbb Z[X]\text{ and }t\in\mathbb Z.
$$

Let $\overline E_k:\mathbb Z[X]/Q_{n,j}\to R^k$ send $[f]$ to the first $k$ values $f(j+pt)\bmod p^n$ for $0\le t < k$. Then

$$
|\ker \overline E_k|=p^{\sum_{k\le i < b}(n-e_i)},
$$

with the empty sum equal to zero. The first $b$ points test membership in $Q_{n,j}$. No set of fewer than $b$ points anywhere in $j+p\mathbb Z$ does: for every such set there is an integer polynomial outside $Q_{n,j}$ whose values there are all divisible by $p^n$.

## Depends on

- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Congruence modulo an integer](../../../../GroupTheory/group-basics/congruence-modulo.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md)
- [The $p$-adic valuation of a factorial at a multiple of $p$](factorial-valuation-at-multiple.md)
- [Bounds for the factorial valuation cutoff](factorial-cutoff-bounds.md)

## Proof depends on

- [Exact image and invariant factors of a residue-class value table](exact-image-and-invariant-factors-of-a-residue-class-value-table.md): taking a prefix retains the corresponding initial difference coordinates.
- [The divisibility of a spaced falling product on multiples of $p$](spaced-products.md)
- [Factorial divisibility of a product of consecutive integers](consecutive-integer-product.md): the evaluation condition includes negative $t$.
- [First isomorphism theorem for modules](../../../modules/first-isomorphism-theorem-modules.md): identify the additive quotient with the image of the first $b$ evaluations.

## Sources

The remainder statements, kernel order and optimal sample size are derived here.

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242, arXiv:1304.7450v3, §3, Remark 2, (4), p. 10 (not read; unverified), for $Q_{n,j}$, and Definition 3.1, p. 13 (not read; unverified), for $G_k$.
