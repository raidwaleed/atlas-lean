# Maximin share allocations need not exist

Throughout, $N = \{1, \dots, n\}$ is a finite set of $n \ge 1$ agents and $M$ a finite set of indivisible goods; agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) \ge 0$. A complete allocation $X$ gives each good to one agent, agent $i$ receiving the bundle $X_i$. The [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) $\mu_i$ of agent $i$ is the maximum, over all complete allocations $Y$, of the smallest value $v_i(Y_j)$ of a bundle of $Y$, and a complete allocation $X$ is [MMS](alpha-maximin-share-allocation.md) if $v_i(X_i) \ge \mu_i$ for every agent $i$.

For every $n \ge 3$ there are instances with $n$ agents, at most $3n + 4$ goods and nonnegative additive valuations in which no complete allocation is MMS: every complete allocation $X$ gives some agent $i$ a bundle with $v_i(X_i) < \mu_i$.

See [An instance of three agents and nine goods with no maximin share allocation](maximin-share-nine-goods-three-agents.md), [Maximin share allocations with at most five more goods than agents](maximin-share-allocations-few-goods.md), [For each $n \ge 4$, instances in which every allocation gives some agent at most $1 - n^{-4}$ of her maximin share](maximin-share-gap-inverse-fourth-power.md) and [Maximin shares when all agents but one share a valuation](maximin-shares-shared-valuation.md) for further results on the existence of MMS allocations.

## Sources

- D. Kurokawa, A. D. Procaccia, J. Wang, "Fair Enough: Guaranteeing Approximate Maximin Shares", Journal of the ACM 65(2) (2018); EC 2016.
- U. Feige, A. Sapir, L. Tauber, "A tight negative example for MMS fair allocations", WINE 2021, arXiv:2104.04977.
