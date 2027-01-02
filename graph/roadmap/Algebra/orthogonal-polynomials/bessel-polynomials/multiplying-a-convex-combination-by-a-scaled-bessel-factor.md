# Multiplying a convex combination of scaled Bessel polynomials by one more scaled factor

For each integer $s\ge 0$, use the Bessel polynomial in the normalization of Berg and Vignat:

$$
q_s(u)=\sum_{r=0}^{s}\frac{2^r s!\,(2s-r)!}{(2s)!\,(s-r)!\,r!}\,u^r.
$$

Let $\ell'\le L'$ and $n$ be nonnegative integers and $a\in[0,1]$. Let $\gamma_{\ell'},\ldots,\gamma_{L'}$ be nonnegative real numbers with sum $1$. There are real numbers $\beta_i$ for $\min(\ell',n)\le i\le L'+n$, all nonnegative and with sum $1$, such that for every $u\in\mathbb R$,

$$
\Bigl(\sum_{j=\ell'}^{L'}\gamma_j\,q_j\bigl((1-a)u\bigr)\Bigr)\,q_n(au)=\sum_{i=\min(\ell',n)}^{L'+n}\beta_i\,q_i(u).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real numbers, for the scaled arguments and the polynomial identity.
- [Weight vectors of the standard simplex](../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/mem-range-weights-iff.md), for the weights $\gamma_j$ and $\beta_i$.

## Proof depends on

- [Two scaled Bessel polynomials as a convex combination](two-scaled-bessel-polynomials-as-a-convex-combination.md), applied to each product $q_n(au)\,q_j((1-a)u)$.

## Expansion

Source check: compare the statement with the inductive step of Berg–Vignat, §3.5, p. 13, where the double sum is regrouped over the output index.

## Sources

- The statement in this form and its proof are derived here. It is the inductive step of the proof of Theorem 2.6 in Christian Berg and Christophe Vignat, *Linearization coefficients of Bessel polynomials and properties of Student $t$-distributions*, *Constructive Approximation* **27** (2008), no. 1, 15–32, <https://doi.org/10.1007/s00365-006-0643-6>; arXiv:math/0506458v1, §3.5, p. 13 (not read; unverified).
