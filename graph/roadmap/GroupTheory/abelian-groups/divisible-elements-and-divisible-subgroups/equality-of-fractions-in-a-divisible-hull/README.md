# Equality of fractions in a divisible hull

Let $M$ be a commutative additive monoid. Write $n\cdot x$ for the sum of $n$ copies of $x\in M$. Its divisible hull is the localization that allows positive integers as denominators. Write $[m,s]$ for the element represented by numerator $m\in M$ and positive integer $s$. For $m,m'\in M$ and positive integers $s,s'$, one has $[m,s]=[m',s']$ if and only if there is a positive integer $u$ such that $u\cdot(s'\cdot m)=u\cdot(s\cdot m')$.

## Idea

The extra multiplier cannot always be cancelled. In the additive group $\mathbb Z/2\mathbb Z$, doubling makes the numerators $1$ and $0$ equal. Taking $u=2$ in the test therefore identifies $[1,1]$ with $[0,1]$, although $1$ and $0$ were distinct before localization.

## Statements

- [Cross-multiplication in the divisible hull](cross-multiplication-in-the-divisible-hull.md) — `DivisibleHull.mk_eq_mk`.

## In Mathlib

- [`DivisibleHull`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/GroupTheory/DivisibleHull.lean#L54 "DivisibleHull") defines the localized additive monoid in which the fractions are compared.
