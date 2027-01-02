# An instance of three agents and nine goods with no maximin share allocation

Let three agents $0$, $1$ and $2$ value nine goods as in [Feige, Sapir and Tauber's instance of three agents and nine goods](../nine-goods-valuation.md), agent $i$ valuing good $g$ at $v_i(g)$ and each set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$. A complete allocation $X$ gives each good to one agent, agent $i$ receiving the bundle $X_i$, and the [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) $\mu_i$ of agent $i$ is the maximum, over all complete allocations $Y$, of the smallest value $v_i(Y_j)$ of a bundle of $Y$. Then:

1. every value $v_i(g)$ is nonnegative;
2. $\mu_i = 40$ for every agent $i$;
3. every complete allocation $X$ gives some agent $i$ a bundle with $v_i(X_i) \le 39$, which is $v_i(X_i) \le \tfrac{39}{40} \mu_i$;
4. so every complete allocation $X$ gives some agent $i$ a bundle with $v_i(X_i) < \mu_i$.

See [Maximin share allocations need not exist](maximin-share-allocations-need-not-exist.md) for instances with more agents.

## Proof sketch

(outline; not compared with the source's proof) For the $39/40$ instance the impossibility is certified by checking all $3^9$ complete allocations of the nine goods to the three agents.

## Sources

- U. Feige, A. Sapir, L. Tauber, "A tight negative example for MMS fair allocations", WINE 2021, arXiv:2104.04977.
