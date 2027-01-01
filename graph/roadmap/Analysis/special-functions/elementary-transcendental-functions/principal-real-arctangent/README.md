# Principal real arctangent

For a real number $x$, its arctangent is the unique $\theta\in(-\pi/2,\pi/2)$ with $\tan\theta=x$.

## Idea

On a right triangle the slope can grow without bound, while its inclination approaches a right angle. This explains why finite slopes never attain either endpoint of the chosen interval.

## Statements

- [The inverse tangent between its nearest poles](the-inverse-tangent-between-its-nearest-poles.md) (`Real.arctan`)

## In Mathlib

- [The complex arctangent agrees with the real branch on the real axis](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Complex/Arctan.lean#L88 "Complex.ofReal_arctan") (`Mathlib/Analysis/SpecialFunctions/Complex/Arctan`, `Complex.ofReal_arctan`)
- [The derivative of the real branch at every real input](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Trigonometric/ArctanDeriv.lean#L84 "Real.hasDerivAt_arctan") (`Mathlib/Analysis/SpecialFunctions/Trigonometric/ArctanDeriv`, `Real.hasDerivAt_arctan`)
