# Decoding the ghosts recovers the original coordinate

Let $R$ be a commutative ring with identity in which the image of the prime number $p$ is invertible. Starting with indeterminates $X_0,X_1,\ldots$, form their Witt polynomials $W_j(X)=\sum_{i=0}^{j}p^i X_i^{p^{j-i}}$. Let $U_n\in R[Y_0,Y_1,\ldots]$ be the polynomials in independent ghost variables $Y_j$ defined recursively by $U_n=\bigl(Y_n-\sum_{i<n}p^iU_i^{p^{n-i}}\bigr)p^{-n}$, so that $U_n$ involves only $Y_0,\ldots,Y_n$. Then for every $n\geq0$,

$$U_n\bigl(W_0(X),\ldots,W_n(X)\bigr)=X_n.$$

Here the substitution starts with the original coordinates: it forms their ghosts and decodes them. The equality holds as polynomials, not just after evaluation on a particular sequence.

## Related results

- [Recovering a coordinate recursively from formal ghosts](inverse-recursion.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §4.2, p. 6, discussion preceding Lemma 4.2.2, for this direction of the change of coordinates over the rationals. The pinned statement treats every ring in which $p$ is invertible.
- Mathlib, revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`: [aeval_wittPolynomial_xInTermsOfW](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L234 "aeval_wittPolynomial_xInTermsOfW").
