# Leading term of a multivariate polynomial

Let $R$ be a commutative semiring, $I$ a set of variable indices and $\preceq$ a monomial order on the finitely supported exponent vectors $I\to\mathbb N$. For a nonzero polynomial $f=\sum_a c_a X^a$ in $R[X_i\mid i\in I]$, let $b$ be the greatest exponent under $\preceq$ with $c_b\ne 0$. The **leading term** of $f$ is the polynomial $c_b X^b$, including its coefficient. The leading term of the zero polynomial is zero.

## Sources

- Mathlib, [`MonomialOrder.leadingTerm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L129-L130 "MonomialOrder.leadingTerm"), [the leading exponent and coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L113-L119) and [`MonomialOrder.leadingTerm_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L752-L753 "MonomialOrder.leadingTerm_zero").
