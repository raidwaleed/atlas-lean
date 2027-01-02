# For each $n \ge 4$, instances in which every allocation gives some agent at most $1 - n^{-4}$ of her maximin share

For every integer $n \ge 4$ there are a set of $m \le 3n + 3$ indivisible goods and values $v_i(g) \ge 0$ of the goods $g$ to agents $i = 1, \dots, n$, with $v_i(S) = \sum_{g \in S} v_i(g)$ for a set $S$ of goods, such that every agent's [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) $\mu_i$ is positive and every complete allocation $X$ gives some agent $i$ a bundle with

$$v_i(X_i) \le \left(1 - n^{-4}\right) \mu_i.$$

Here a complete allocation $X$ gives each good to one agent, agent $i$ receiving the bundle $X_i$, and $\mu_i$ is the maximum, over all complete allocations $Y$, of the smallest value $v_i(Y_j)$ of a bundle of $Y$.

See [Maximin share allocations need not exist](maximin-share-allocations-need-not-exist.md).

## Sources

- U. Feige, A. Sapir, L. Tauber, "A tight negative example for MMS fair allocations", WINE 2021, arXiv:2104.04977.
