# Uniqueness of a power-multiplicative algebra norm

Let $K$ be a complete nontrivially normed field and $L$ an algebraic field extension of $K$. If two algebra norms on $L$ are power-multiplicative, then they are equal. Power-multiplicativity requires the norm of a positive integral power to be the corresponding power of the norm. Nontrivially normed means that some nonzero scalar has norm different from one. An algebra norm here is a ring norm $p$ satisfying $p(c x)=\|c\|p(x)$ for $c\in K$, $x\in L$.

## Idea

An element of an algebraic extension lies in a finite-dimensional intermediate field. Comparing norms there and taking high powers removes fixed comparison constants.

## Statements

- [Agreement on every element of an algebraic field extension](agreement-on-every-element-of-an-algebraic-field.md) (`IsPowMul.unique`)

## In Mathlib

- [Turning a bound between power-multiplicative norms into a contraction](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Unbundled/IsPowMulFaithful.lean#L65 "contraction_of_isPowMul") (`Analysis/Normed/Unbundled/IsPowMulFaithful`)
- [Constructing a submultiplicative seminorm from a bounded multiplication estimate](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Unbundled/SeminormFromBounded.lean#L255 "seminormFromBounded") (`Analysis/Normed/Unbundled/SeminormFromBounded`)
- [Modifying a seminorm using powers of a designated element](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Unbundled/SeminormFromConst.lean#L113 "seminormFromConst") (`Analysis/Normed/Unbundled/SeminormFromConst`)
- [Smoothing a nonarchimedean ring seminorm using powers](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Unbundled/SmoothingSeminorm.lean#L527 "smoothingSeminorm") (`Analysis/Normed/Unbundled/SmoothingSeminorm`)
