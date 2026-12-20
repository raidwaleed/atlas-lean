# Mirzakhani’s Weil–Petersson volume polynomials

For an oriented hyperbolic surface of genus $g$ with $n\ge 1$ labeled
geodesic boundaries or cusps and $2g-2+n>0$, Mirzakhani expresses the
Weil–Petersson volume as a polynomial in the squared boundary lengths.
Its coefficients encode intersection numbers on the compactified moduli
space of pointed curves.

## Idea

Symplectic reduction explains why squared lengths occur. Cutting off
pairs of pants leads to a recursive calculation. The normalization
matters: for a one-holed torus the stack volume is half the topological
volume.

## Statements

- [Weil–Petersson volumes of bordered hyperbolic surfaces and Mirzakhani's recursion](intersection-formula-and-volume-recursion.md)
- [Moduli of bordered hyperbolic surfaces with prescribed lengths](moduli-of-bordered-hyperbolic-surfaces.md)
- [Weil–Petersson volume and the generic stabilizer](weil-petersson-volume-conventions.md)
- [Mirzakhani’s volume polynomial in squared boundary lengths](polynomiality-in-squared-boundary-lengths.md)

## In Mathlib

- [MvPolynomial.eval_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L266 "MvPolynomial.eval_monomial")
- [MvPolynomial.eval_sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L294 "MvPolynomial.eval_sum")
- [MvPolynomial.totalDegree_monomial_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L521 "MvPolynomial.totalDegree_monomial_le")
- [MvPolynomial.totalDegree_finsetSum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L544 "MvPolynomial.totalDegree_finsetSum")
- [Finset.sum_pow_eq_sum_piAntidiag](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Multinomial.lean#L350 "Finset.sum_pow_eq_sum_piAntidiag")

## Sources

- Alex Wright, [*A tour through Mirzakhani's work on moduli spaces of Riemann surfaces*](https://arxiv.org/abs/1905.01753v2), arXiv:1905.01753v2, 11 February 2020, §2.8, pp. 8–9, footnotes 1 and 3 on pp. 9 and 16, §§5–7, pp. 13–19, and §8.1, p. 20. The arXiv listing, read 20 December 2026, records acceptance by the Bulletin of the AMS.
