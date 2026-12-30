# Excluding factor degrees of an integer polynomial by the valuations of its coefficients

Let $p$ be a prime and let $v_p$ be the $p$-adic valuation on $\mathbb Q$, with $v_p(0)=\infty$. Let $n\ge1$, $\ell\ge0$ and $k$ be integers with $\ell<k\le n$, and let $b_0,\ldots,b_n$ be integers with $b_0\ne0$ and

1. $p\nmid b_n$;
2. $p\mid b_j$ for $0\le j\le n-\ell-1$;
3. $v_p(b_0)<v_p(b_j)+j/k$ for $1\le j\le n$, which holds whenever $b_j=0$.

Let $a_0,\ldots,a_n$ be integers such that $p$ divides neither $a_0$ nor $a_n$. Then the polynomial

$$
\sum_{j=0}^na_jb_jX^j
$$

has no factor in $\mathbb Q[X]$ whose degree $d$ satisfies $\ell+1\le d\le k$.

In particular this holds for all integers $a_0,\ldots,a_n$ with $|a_0|=|a_n|=1$. The other $a_j$ are arbitrary.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb Q$

## Proof depends on

- The $p$-adic absolute value extends to an algebraic closure of $\mathbb Q_p$ (`PadicAlgCl.norm_extends` in Mathlib), as a multiplicative absolute value that satisfies the ultrametric inequality; in the corresponding valuation $v$, with $v(0)=\infty$, a finite sum in which one term has valuation strictly less than all the others has the valuation of that term, in particular it is not $0$ (for two terms, `IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm` in Mathlib; by induction for more).
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the valuations of the products of coefficients
- [p-adic integrality is equivalent to norm at most one](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/is-integral-padic-int-iff-norm-le-one.md)
- [Viète’s formulas for a product of linear factors](../multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md)

## Expansion

A good expansion gives the two facts on the roots in an algebraic closure of $\mathbb Q_p$ that the proof uses: at most $\ell$ of them are units, and each of them has valuation less than $1/k$. It also compares the statement with Lemma 1 in §2 of the article cited below, which speaks of the slopes of a Newton polygon.

## Related topics

- [Dumas irreducibility criterion](irreducible-of-dumas-padic-criterion.md)
- [Irreducibility of Bessel polynomials with integer coefficient multipliers](../../orthogonal-polynomials/bessel-polynomials/irreducibility-with-integer-multipliers.md) and [weighted binomial-coefficient polynomials](../../orthogonal-polynomials/diagonal-laguerre-polynomials/weighted-binomial-polynomials-are-irreducible-for-almost-all-degrees.md), two families with integer multipliers $a_j$

## Sources

- M. Filaseta and O. Trifonov, *The irreducibility of the Bessel polynomials*, Journal für die reine und angewandte Mathematik 550 (2002), 125–140, doi:[10.1515/crll.2002.069](https://doi.org/10.1515/crll.2002.069), §2, Lemma 1: background, for the exclusion of a range of factor degrees by the slopes of a Newton polygon.
- The statement in this form, with conditions on the valuations and with multipliers prime to $p$, and its proof are derived here.
