# Principal complex square root

For $z\in\mathbb C$, its principal square root is the complex power $z^{1/2}$, computed using the principal logarithm for $z\ne0$ and equal to zero at $z=0$. For $z\ne0$ the principal logarithm is $\log|z|+i\arg z$, with $-\pi<\arg z\le\pi$.

## Idea

Halving the chosen argument puts the root in the closed right half-plane. On its imaginary boundary the root of a negative real number has positive imaginary part.

## Statements

- [Selecting the half power](selecting-the-half-power.md) (`Complex.sqrt`)

## In Mathlib

- [Differentiating the selected square root away from the nonpositive real axis](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Complex/SqrtDeriv.lean#L37 "Complex.hasDerivAt_sqrt") (`Mathlib/Analysis/Complex/SqrtDeriv`, `Complex.hasDerivAt_sqrt`)
