# Coefficient supremum norm of a polynomial

For a polynomial $P$ over a seminormed ring, its coefficient supremum norm is the largest norm of a nonzero coefficient, or $0$ if $P=0$. The defining Gauss seminorm uses radius one, so each coefficient has weight one.

## Idea

The degree tells you where the coefficients stop, but not how large any of them are. At radius one no power of the radius changes their relative sizes.

## Statements

- [The largest norm among the coefficients](the-largest-norm-among-the-coefficients.md) — `Polynomial.supNorm`.

## In Mathlib

- [`Polynomial.supNorm_def'`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Polynomial/Norm.lean#L58 "Polynomial.supNorm_def'") — finite-support maximum with the zero case.
