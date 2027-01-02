# Exactly which variables occur in a Witt polynomial

Let $p$ be prime and let $R$ be a commutative ring with identity and characteristic zero. For each $n\ge 0$, consider the polynomial

$$W_n(X)=\sum_{i=0}^{n} p^i X_i^{\,p^{n-i}}\quad\text{in }R[X_0,X_1,\ldots],$$

with each integer coefficient mapped to $R$. The variables that occur with positive exponent in a monomial with nonzero coefficient are **exactly** $X_0,\ldots,X_n$. This is equality of variable sets, not merely an upper bound. It does not assume that $p$ is invertible in $R$.

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §4.2, equation (4.2.1), p. 6, for the defining polynomial at a prime parameter over the integers. The exact variable-set statement over $R$ is the pinned theorem below.
- Mathlib, revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`: [vars_wittPolynomial](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L130 "vars_wittPolynomial").
