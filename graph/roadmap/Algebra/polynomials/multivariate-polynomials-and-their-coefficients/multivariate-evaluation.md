# Evaluation of a multivariate polynomial in its coefficient semiring

Let $R$ be a commutative semiring, $I$ a set and $x:I\to R$ a choice of values for the variables. **Evaluation at $x$** is the semiring homomorphism $R[X_i\mid i\in I]\to R$ given by

$$
\sum_a c_a X^a \longmapsto \sum_{a:c_a\ne 0} c_a\prod_{i:a_i\ne 0} x_i^{a_i}.
$$

Only finitely many coefficients are nonzero, and each exponent vector $a:I\to\mathbb N$ has finite support. The empty sum is $0$ and the empty product is $1$, so constants evaluate to themselves even for $I=\varnothing$.

## Sources

- Mathlib, [`MvPolynomial.eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L255-L256 "MvPolynomial.eval"), with [`MvPolynomial.eval_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L258-L260 "MvPolynomial.eval_eq").
