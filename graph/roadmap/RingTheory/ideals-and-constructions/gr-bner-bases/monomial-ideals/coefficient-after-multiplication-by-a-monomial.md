# Coefficient shift under multiplication by a monomial

Let $A$ be a commutative semiring with identity, possibly the zero semiring, and let $V$ be any set of variables, possibly empty. For a finitely supported function $a:V\to\mathbb N$, write $x^a$ for its monomial and $[x^a]f$ for the coefficient at $a$ in a polynomial $f\in A[x_i:i\in V]$.

For any two such exponents $m,s$, any $r\in A$ and any such $f$,

$$
[x^{m+s}]\bigl(f\,(r x^s)\bigr)=([x^m]f)\,r,
$$

where exponents are added coordinatewise.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.coeff_mul_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L654 "MvPolynomial.coeff_mul_monomial").
