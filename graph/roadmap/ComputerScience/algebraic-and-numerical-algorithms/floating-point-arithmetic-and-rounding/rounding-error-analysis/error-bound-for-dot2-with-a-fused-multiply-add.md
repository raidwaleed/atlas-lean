# Error bound for Dot2 with a fused multiply-add

Let $p\ge1$ and $n\ge1$ be integers with $n\varepsilon<1$, $\varepsilon=2^{-p}$, and put $\gamma_k=k\varepsilon/(1-k\varepsilon)$. Let $r$ be the result of [Dot2 with a fused multiply-add](dot2-with-a-fused-multiply-add.md) for numbers $x_1,\dots,x_n$, $y_1,\dots,y_n$ of the format, and let

$$
d=\sum_{i=1}^nx_iy_i,\qquad A=\sum_{i=1}^n|x_iy_i| .
$$

1. With unbounded exponents,

    $$
    |r-d|\le\varepsilon|d|+\gamma_n^2A .
    $$

    With gradual underflow and least exponent $q$ the same holds if $\lfloor\log_2|x_i|\rfloor+\lfloor\log_2|y_i|\rfloor-2p+2\ge q$ for every $i$ with $x_iy_i\ne0$.
2. With gradual underflow, least exponent $q$ and $\eta=2^q$, without a condition on the products,

    $$
    |r-d|\le\varepsilon|d|+\gamma_n^2A+(1+\varepsilon)(1+\gamma_n\gamma_{n-1})\,\frac{n\eta}2 .
    $$

    The last term is at most $5n\eta$ if $n\varepsilon\le2/3$.

## Depends on

- [The Dot2 algorithm with a fused multiply-add](dot2-with-a-fused-multiply-add.md)
- [The constant $\gamma_n$ of rounding error analysis](gamma.md)

## Proof depends on

- [The residual of a product by a fused multiply-add with gradual underflow](../floating-point-rounding/fused-multiply-add-residual-with-gradual-underflow.md)
- [The sum of the rounding errors of recursive summation](rounding-errors-of-recursive-summation.md)
- [The constant $\gamma_n$ of rounding error analysis](gamma.md), for products of at most $n$ factors $1+z$ with $|z|\le\varepsilon$ in the estimate of $s_n$
- [Gradual underflow does not change the rounding of multiples of the least spacing](../floating-point-rounding/rounding-integer-multiples-of-the-least-spacing.md), for the relative error of each addition

## Expansion

Compare the bounds with Proposition 5.5 of the article cited below, in particular the term for underflow and the range of $n\varepsilon$ for it.

## Sources

- T. Ogita, S. M. Rump and S. Oishi, *Accurate Sum and Dot Product*, *SIAM Journal on Scientific Computing* **26** (2005), no. 6, 1955–1988, <https://doi.org/10.1137/030601818>, Section 5, Proposition 5.5 (not read; unverified): background, for the error bound of the compensated dot product.
- The statement in this form and its proof are derived here.
