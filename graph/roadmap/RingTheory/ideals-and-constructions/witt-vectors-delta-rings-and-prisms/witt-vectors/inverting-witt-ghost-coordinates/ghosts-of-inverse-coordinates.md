# The recovered coordinates have the prescribed ghosts

Let $R$ be a commutative ring with identity and let the image in $R$ of a prime number $p$ be a unit. Write $W_n(X)=\sum_{i=0}^n p^i X_i^{p^{n-i}}$ for the $n$th Witt polynomial, and let $U_n\in R[Y_0,Y_1,\ldots]$ be the polynomials in independent ghost variables $Y_j$ defined recursively by $U_n=\bigl(Y_n-\sum_{i<n}p^iU_i^{p^{n-i}}\bigr)p^{-n}$, so that $U_n$ involves only $Y_0,\ldots,Y_n$. For every $n\geq 0$,

$$W_n\bigl(U_0(Y),\ldots,U_n(Y)\bigr)=Y_n.$$

This is an identity in the polynomial ring over $R$. Substitution starts with formal ghost values, computes coordinates, and then recovers the original ghost value at position $n$.

## Related results

- [Recovering a coordinate recursively from formal ghosts](inverse-recursion.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §4.2, p. 6, discussion preceding Lemma 4.2.2, for the two inverse substitutions over the rationals. The pinned theorem below only requires $p$ to be a unit in $R$.
- Mathlib, revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`: [aeval_xInTermsOfW_wittPolynomial](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L220 "aeval_xInTermsOfW_wittPolynomial").
