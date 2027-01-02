# Real and complex algebras of continuous functions

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$ and $X$ a topological space. A continuous real-valued function $f$ on $X$ is lifted to the continuous $\mathbb K$-valued function $x\mapsto f(x)$, viewing each real number as an element of $\mathbb K$.

## Idea

The lift identifies real functions with the self-adjoint $\mathbb K$-valued ones and respects order and spectrum, which lets real and complex function algebras be compared.

## Statements

- [Lifting real functions to real or complex scalars (`ContinuousMap.realToRCLike`)](lifting-real-functions-to-real-or-complex-scalar.md)

## In Mathlib

- [Restricting scalars to the reals commutes with forgetting boundedness on star subalgebras of bounded functions](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/RCLike/BoundedContinuous.lean#L32 "RCLike.restrict_toContinuousMap_eq_toContinuousMapStar_restrict")
