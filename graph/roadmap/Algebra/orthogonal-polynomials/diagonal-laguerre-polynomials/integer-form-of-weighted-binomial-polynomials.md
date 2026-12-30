# The integer form of the weighted binomial-coefficient polynomials

Let $m$ be a positive integer, let $a_0,\ldots,a_m$ be integers, and let

$$
f(X)=\sum_{j=0}^ma_j\binom{2m}{m-j}\frac{X^j}{j!}\in\mathbb Q[X].
$$

Then

$$
m!\,f(X)=\sum_{j=0}^ma_j\binom mj(m+j+1)(m+j+2)\cdots(2m)\,X^j,
$$

where the empty product for $j=m$ is $1$. So $G=m!\,f$ has integer coefficients; the coefficient of $X^m$ is $a_m$ and the constant term is $a_0\,(m+1)(m+2)\cdots(2m)$. For every $d$, $G$ has a factor of degree $d$ in $\mathbb Q[X]$ if and only if $f$ has one.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb Q$

## Proof depends on

The coefficients are compared with the identity $\binom mj\,j!\,(m-j)!=m!$ for $0\le j\le m$ (`Nat.choose_mul_factorial_mul_factorial` in Mathlib) and with the splitting $(2m)!=(m+j)!\,(m+j+1)(m+j+2)\cdots(2m)$ of the product of the first $2m$ positive integers.

## Expansion

Compare the coefficients with the polynomial $G$ in the article cited below.

## Sources

- Michael Filaseta and Richard L. Williams, Jr., *On the irreducibility of a certain class of Laguerre polynomials*, Journal of Number Theory 100 (2003), 229–250, doi:[10.1016/S0022-314X(02)00129-4](https://doi.org/10.1016/S0022-314X(02)00129-4), §2, for the polynomial $G$. The formula in this form is derived here.
