# Fourier multipliers on tempered distributions

Let $E$ be a finite-dimensional real inner product space with its Borel sets and let $F$ be a complex normed space. For a symbol $g:E→ℂ$, its multiplier is the continuous linear operator on $F$-valued tempered distributions obtained by applying the Fourier transform, then the multiplication operator associated to $g$, then the inverse Fourier transform. This definition is made for every $g$, not only for symbols of temperate growth.

## Idea

This changes the frequency representation before returning to the original coordinates. It is not pointwise multiplication of the original distribution in its spatial variable.

## Statements

- [Multipliers in frequency coordinates](multipliers-in-frequency-coordinates.md) (`TemperedDistribution.fourierMultiplierCLM`)

## In Mathlib

- [`TemperedDistribution.smulLeftCLM_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L257 "TemperedDistribution.smulLeftCLM_apply_apply") — how the product is evaluated on a Schwartz test.
- [`SchwartzMap.smulLeftCLM_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L755 "SchwartzMap.smulLeftCLM_apply_apply") — pointwise multiplication for a symbol of temperate growth.
- [`SchwartzMap.smulLeftCLM`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L745 "SchwartzMap.smulLeftCLM") — the zero convention when the symbol lacks temperate growth.
