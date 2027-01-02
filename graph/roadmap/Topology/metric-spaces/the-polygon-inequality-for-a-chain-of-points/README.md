# The polygon inequality for a chain of points

Let $d:X\times X\to[0,\infty]$ vanish on the diagonal, be symmetric and satisfy the triangle inequality. Take any sequence $(x_n)$ in $X$ and natural numbers $m\le n$. Then $d(x_m,x_n)\le\sum_{i=m}^{n-1}d(x_i,x_{i+1})$, using extended nonnegative distances and the empty sum when $m=n$.

## Idea

Insert the intermediate points one at a time. Each triangle inequality replaces one direct leg by two legs without decreasing the bound.

## Statements

- [Endpoint distance is at most the chain length (`edist_le_Ico_sum_edist`)](endpoint-distance-is-at-most-the-chain-length.md)

## In Mathlib

- [The same polygon inequality for ordinary real-valued pseudometric distances](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/MetricSpace/Pseudo/Basic.lean#L34 "dist_le_Ico_sum_dist")
