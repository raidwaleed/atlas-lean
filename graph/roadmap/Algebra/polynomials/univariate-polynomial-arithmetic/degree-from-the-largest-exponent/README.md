# Degree from the largest exponent

Let $p$ be a polynomial in one variable over a semiring. Its degree lies in the natural numbers with a new least element $\bot$ adjoined. If $p$ is nonzero, its degree is the largest exponent with nonzero coefficient; the degree of the zero polynomial is $\bot$.

## Idea

The extra bottom value puts zero below every nonzero constant without treating its degree as an ordinary natural number.

## Statements

- [Degree from the largest exponent](statement.md) — `Polynomial.degree`.
- [Leading coefficient of a polynomial](leading-coefficient-of-a-polynomial.md): the coefficient at the natural degree.
- [Degree bound for a difference of polynomials](degree-bound-for-a-difference-of-polynomials.md): an upper bound without a cancellation hypothesis.
- [Degree drop for equal leading terms](degree-drop-for-equal-leading-terms.md): strict decrease when the leading terms agree.

## In Mathlib

- [A polynomial with at most one supported exponent equals its leading monomial — `Polynomial.monomial_natDegree_leadingCoeff_eq_self`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Polynomial/Degree/Monomial.lean#L40 "Polynomial.monomial_natDegree_leadingCoeff_eq_self")
- [The two-coefficient expansion of any polynomial of degree at most one — `Polynomial.eq_X_add_C_of_degree_le_one`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Polynomial/Degree/SmallDegree.lean#L32 "Polynomial.eq_X_add_C_of_degree_le_one")
- [For a nonzero polynomial, the natural degree is itself a supported exponent.](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Polynomial/Degree/Support.lean#L124 "Polynomial.natDegree_mem_support_of_ne_zero")
