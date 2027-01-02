# Maximin share allocations with at most five more goods than agents

Let $N$ be a finite set of $n \ge 1$ agents and $M$ a finite set of $m \le n + 5$ indivisible goods, possibly empty. Agent $i$ values good $g$ at $v_i(g) \ge 0$ and each set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$. A complete allocation $X$ gives each good to one agent, agent $i$ receiving the bundle $X_i$, and the [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) $\mu_i$ of agent $i$ is the maximum, over all complete allocations $Y$, of the smallest value $v_i(Y_j)$ of a bundle of $Y$. Then some complete allocation $X$ is [MMS](alpha-maximin-share-allocation.md): $v_i(X_i) \ge \mu_i$ for every agent $i$.

See [Maximin share allocations need not exist](maximin-share-allocations-need-not-exist.md) and [An instance of three agents and nine goods with no maximin share allocation](maximin-share-nine-goods-three-agents.md) for instances without MMS allocations.

## Remarks

Nine goods is the minimum for a negative example.

## Proof sketch

(outline; not compared with the source's proof) Existence for $m \le n + 5$ is proved by a structural case analysis that repeatedly assigns a bundle to one agent and recurses on a smaller instance with maximin shares at least as large for the others.

## Sources

- U. Feige, A. Sapir, L. Tauber, "A tight negative example for MMS fair allocations", WINE 2021, arXiv:2104.04977.
