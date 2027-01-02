# Integral curves of time-dependent vector fields

Let $E$ be a real normed space, $v:ℝ×E→E$ a time-dependent vector field, $S⊆ℝ$, and $γ:ℝ→E$ a curve. The curve is an integral curve on $S$ exactly when, for every $t∈S$, the vector $v(t,γ(t))$ is a derivative of $γ$ at $t$ within $S$.

## Idea

At an endpoint the condition tests the curve from times in the specified set, not from all nearby times. A constant curve is an example whenever the field vanishes at its position throughout the time set.

## Statements

- [An integral curve on a set of times](an-integral-curve-on-a-set-of-times.md) (`IsIntegralCurveOn`)

## In Mathlib

- [`IsIntegralCurveOn.comp_add`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/ODE/Transform.lean#L41 "IsIntegralCurveOn.comp_add") — Shifting the time parameter of an integral curve.
