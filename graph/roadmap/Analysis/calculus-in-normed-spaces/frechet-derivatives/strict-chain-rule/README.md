# Strict chain rule

Let $E,F$ be normed spaces over a nontrivially normed field $K$, and let $G$ be a topological $K$-module with continuous addition and scalar multiplication. If $f:E→F$ has strict derivative $A$ at $x$ and $g:F→G$ has strict derivative $B$ at $f(x)$, then $g∘f$ has strict derivative $B∘A$ at $x$.

## Idea

Strict derivatives approximate differences between two nearby inputs. The first approximation sends their separation through $A$; the second sends the result through $B$.

## Statements

- [Strict chain rule](strict-chain-rule.md) (`HasStrictFDerivAt.comp`)

## In Mathlib

- [The one-variable chain rule along a filter](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/Comp.lean#L75 "HasDerivAtFilter.scomp") (`Deriv/Comp`)
- [Precomposing with scalar multiplication](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/CompMul.lean#L45 "deriv_comp_mul_left") (`Deriv/CompMul`)
- [Translating the input before differentiating](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Deriv/Shift.lean#L31 "HasDerivAt.comp_const_add") (`Deriv/Shift`)
