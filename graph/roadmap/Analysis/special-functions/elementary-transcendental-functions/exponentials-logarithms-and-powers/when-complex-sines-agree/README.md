# When complex sines agree

For complex numbers $x,y$, one has $\sin x=\sin y$ exactly when there is an integer $k$ with either $y=2k\pi+x$ or $y=(2k+1)\pi-x$.

## Idea

Adding a full turn gives one family of coincidences. Reflecting around a point of the form $\pi/2+k\pi$ gives the other; at an extremum the two families meet.

## Statements

- [The translation and reflection alternatives](the-translation-and-reflection-alternatives.md) (`Complex.sin_eq_sin_iff`)

## In Mathlib

- [Full-turn periodicity supplies the translation alternative](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1062 "Complex.sin_periodic") (`Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic`, `Complex.sin_periodic`)
