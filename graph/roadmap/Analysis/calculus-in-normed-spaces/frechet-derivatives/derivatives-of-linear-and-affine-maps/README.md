# Derivatives of linear and affine maps

For normed spaces over a nontrivially normed field, a continuous affine map has its continuous linear part as its Fréchet derivative at every point.

## Idea

Subtracting the values at two points cancels the translation. The linear part already gives the exact increment, so there is no approximation error.

## Statements

- [The linear part is the derivative](the-linear-part-is-the-derivative.md) (`ContinuousAffineMap.hasFDerivAt`)
- [Avoidance of a fixed value near a point where the derivative is bounded below](avoidance-of-a-fixed-value-near-a-point.md) (`HasFDerivAt.eventually_ne`)

## In Mathlib

- [The one-variable derivative of an affine map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/AffineMap.lean#L44 "AffineMap.hasStrictDerivAt") (`Deriv/AffineMap`)
- [The derivative vector of a linear map on the scalar field](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/Linear.lean#L54 "ContinuousLinearMap.hasDerivAt") (`Deriv/Linear`)
- [A continuous linear equivalence is its own strict derivative](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/Equiv.lean#L50 "ContinuousLinearEquiv.hasStrictFDerivAt") (`FDeriv/Equiv`)
- [A continuous linear map is its own strict derivative](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/Linear.lean#L56 "ContinuousLinearMap.hasStrictFDerivAt") (`FDeriv/Linear`)
