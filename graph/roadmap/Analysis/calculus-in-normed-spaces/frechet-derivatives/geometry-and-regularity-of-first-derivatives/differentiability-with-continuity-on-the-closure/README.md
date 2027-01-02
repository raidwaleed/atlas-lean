# Differentiability with continuity on the closure

For normed spaces $E,F$ over a nontrivially normed field and a subset $S$ of $E$, this condition on $f:E→F$ consists of differentiability within $S$ at every point of $S$ and continuity within the closure of $S$ at every point of that closure.

## Idea

At a boundary point outside the set, the condition only asks that values fit together continuously. It does not require a derivative there.

## Statements

- [Differentiable on the set and continuous on its closure](differentiable-on-the-set-and-continuous-on-its.md) (`DiffContOnCl`)

## In Mathlib

- [Extending a derivative to the closure using a limit on a convex open set](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/Extend.lean#L38 "hasFDerivWithinAt_closure_of_tendsto_fderiv") (`FDeriv/Extend`)
