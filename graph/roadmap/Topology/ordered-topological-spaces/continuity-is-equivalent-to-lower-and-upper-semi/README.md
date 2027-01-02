# Continuity is equivalent to lower and upper semicontinuity

For a map $f$ from a topological space to a linearly ordered set with its order topology, continuity is equivalent to both lower and upper semicontinuity: for each threshold $t$, the sets $\{x:t<f(x)\}$ and $\{x:f(x)<t\}$ are open.

## Idea

The two conditions test opposite families of rays. Together they test a subbasis, so no further open sets need to be checked.

## Statements

- [Continuity is the conjunction of the two semicontinuity conditions (`continuous_iff_lower_upperSemicontinuous`)](continuity-is-the-conjunction-of-the-two-semicon.md)

## In Mathlib

- [Lower semicontinuity tests whether a strict lower bound persists near each point](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Semicontinuity/Defs.lean#L315 "LowerSemicontinuous")
