# Maximin shares when all agents but one share a valuation

Let $N$ be a nonempty finite set of $n$ agents and $M$ a finite set of indivisible goods, possibly empty. Agent $i$ values good $g$ at a real number $v_i(g)$, of any sign, and each set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$. A complete allocation $X$ gives each good to one agent, agent $i$ receiving the bundle $X_i$, and the [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) $\mu_i$ of agent $i$ is the maximum, over all complete allocations $Y$, of the smallest value $v_i(Y_j)$ of a bundle of $Y$.

1. If there is an agent $i_0$ such that $v_i = v_j$ for all agents $i$ and $j$ other than $i_0$, then some complete allocation $X$ gives every agent $i$ a bundle with $v_i(X_i) \ge \mu_i$.
2. If $n \le 2$, then some complete allocation $X$ gives every agent $i$ a bundle with $v_i(X_i) \ge \mu_i$.

See [Maximin share allocations need not exist](maximin-share-allocations-need-not-exist.md).

## Remarks

For $n \le 2$ and nonnegative values, an [MMS allocation](alpha-maximin-share-allocation.md) always exists (cut and choose).

## Sources

- U. Feige, A. Sapir, L. Tauber, "A tight negative example for MMS fair allocations", WINE 2021, arXiv:2104.04977.
