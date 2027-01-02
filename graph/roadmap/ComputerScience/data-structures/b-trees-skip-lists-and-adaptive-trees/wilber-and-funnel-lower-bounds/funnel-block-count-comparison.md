# Block counts and alternations in Wilber's funnels

Let $n,m$ be natural numbers and let $X$ be a sequence of $m$ accesses to keys in $\{i\in\mathbb{N}:i < n\}$. For each access, take the ordered list of left and right labels in [Wilber's funnel bound](funnel-bound.md). A block is a maximal nonempty run of equal labels within one list. Let $B(X)$ be the total number of blocks over the $m$ lists, counting zero for an empty list.

As $m$ grows, the absolute difference between $B(X)$ and the alternation sum $\mathrm{W2}(X)$ is $O(m)$, with a constant and threshold independent of $n$ and of the access sequence.

## Depends on

- [Wilber's funnel bound](funnel-bound.md)
- [Eventual domination by one constant](../../../../Analysis/asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)

## Sources

- Victor Lecomte, Omri Weinstein, "Settling the Relationship Between Wilber's Bounds for Dynamic Optimality", ESA (2020), arXiv:1912.02858.
