# Recovering a coordinate recursively from formal ghosts

Let $p$ be a prime number whose image in a commutative ring $R$ with identity is a unit. Use independent variables $Y_0,Y_1,\ldots$ for the prescribed ghost coordinates. The inverse coordinate polynomials $U_n\in R[Y_0,Y_1,\ldots]$ satisfy

$$U_n=\left(Y_n-\sum_{i=0}^{n-1}p^i U_i^{\,p^{n-i}}\right)(p^{-1})^n.$$

The sum runs only over earlier coordinates and is empty at $n=0$, when $U_0=Y_0$. All coefficients and the inverse of $p$ in this formula are taken in $R$.

## Sources

- Mathlib, revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`: [xInTermsOfW_eq](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L166 "xInTermsOfW_eq").
