# Strict product rule in a normed algebra

Let $A$ be a normed algebra over a nontrivially normed field $K$. Suppose $f,g:K→A$ have strict derivatives $u,v$ at $x$. Then their pointwise product has strict derivative $u g(x)+f(x)v$ there.

## Idea

In the first-order increment one factor varies while the other is fixed. The order of the factors matters if the algebra is not commutative. Inversion and repeated multiplication give related rules for quotients and powers.

## Statements

- [The strict product rule](the-strict-product-rule.md) (`HasStrictDerivAt.mul`)

## In Mathlib

- [Differentiating the reciprocal away from zero](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L58 "hasDerivAt_inv") (`Deriv/Inv`)
- [The natural-power rule without commuting factors](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/Pow.lean#L42 "HasStrictDerivAt.pow'") (`Deriv/Pow`)
- [The derivative of an integer power](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/ZPow.lean#L65 "hasDerivAt_zpow") (`Deriv/ZPow`)
- [The product rule for operator-valued derivatives into a normed algebra](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L164 "HasStrictFDerivAt.mul'") (`FDeriv/Mul`)
- [The Fréchet derivative of an algebra-valued power](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/Pow.lean#L51 "HasStrictFDerivAt.pow'") (`FDeriv/Pow`)
