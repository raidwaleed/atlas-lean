# The sup norm of a bounded continuous function

For a bounded continuous function $f$ into a seminormed additive group, its norm is the infimum of the constants $C\ge 0$ with $\lVert f(x)\rVert\le C$ for all $x$.

## Remarks

The source's claims beyond the statement above.

Let $f$ be a continuous map from any topological space $X$ to a seminormed additive commutative group, with $\lVert f(x)\rVert\le C$ for all $x$. Then $f$ is a bounded continuous function (`BoundedContinuousFunction.ofNormedAddCommGroup`, line 118 of the same pinned `Normed.lean`), and if $C\ge 0$ its norm is at most $C$ (`BoundedContinuousFunction.norm_ofNormedAddCommGroup_le`, line 127). If $X$ is empty, the norm is $0$ (`BoundedContinuousFunction.norm_eq_zero_of_empty`, line 60).

## Sources

Source: Mathlib, [`BoundedContinuousFunction.norm_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Bounded/Normed.lean#L46 "BoundedContinuousFunction.norm_eq").
