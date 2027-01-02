# Positive integer powers preserve extended nonnegative suprema

For any index set $I$, any family $(u_i)_{i\in I}$ in $[0,\infty]$ and any
positive integer $k$,

$$
\left(\sup_{i\in I}u_i\right)^k=\sup_{i\in I}u_i^k.
$$

The [supremum](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) of the empty family in this order is zero,
and $\infty^k=\infty$. No monotonicity or finite upper bound is assumed.

## Sources

- Mathlib, [`ENNReal.iSup_pow_of_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/NNReal/Lemmas.lean#L248-L249).
