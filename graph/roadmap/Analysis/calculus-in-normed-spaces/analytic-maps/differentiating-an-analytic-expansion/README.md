# Differentiating an analytic expansion

Let $E,F$ be normed spaces over a nontrivially normed field $K$. If a formal multilinear power series $p$ represents $f:E→F$ at $x$, then the continuous linear map associated to its one-slot coefficient $p_1$ is a Fréchet derivative of $f$ at $x$.

## Idea

The constant coefficient gives the base value. After subtracting it, the one-slot coefficient accounts for the linear change and the higher degrees contribute a smaller-order error.

## Statements

- [The linear coefficient gives a derivative](the-linear-coefficient-gives-a-derivative.md) (`HasFPowerSeriesAt.hasFDerivAt`)

## In Mathlib

- [Building series for higher derivatives within a set of unique differentiation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Analytic/IteratedFDeriv.lean#L77 "HasFPowerSeriesWithinOnBall.iteratedFDerivWithin") (`Analytic/IteratedFDeriv`)
