# EF1 allocations with connected bundles on a path for up to four agents

Let the goods be the vertices of a path $g_1, g_2, \dots, g_m$ with $m \ge 0$, and let $n \ge 1$ agents have monotone valuations on sets of goods: agent $i$ values every set $S$ of goods at a real number $v_i(S)$, with $v_i(S) \le v_i(T)$ whenever $S \subseteq T$. An allocation gives every good to exactly one agent, and $X_i$ is the bundle of agent $i$. An interval is a set of consecutive goods, possibly empty; an allocation is connected if every bundle is an interval.

A connected allocation is EF1 for connected bundles if for all $i, j$, either $X_j = \emptyset$ or there is a good $g \in X_j$ such that $X_j \setminus \{g\}$ is an interval, so that $g$ is at an end of $X_j$, and $v_i(X_i) \ge v_i(X_j \setminus \{g\})$. It is EF2 for connected bundles if for all $i, j$, either $X_j$ has at most one good or there are two different goods $g, g' \in X_j$ such that $X_j \setminus \{g, g'\}$ is an interval and $v_i(X_i) \ge v_i(X_j \setminus \{g, g'\})$; the two goods may come from the same end of $X_j$.

For $1 \le n \le 4$, a connected EF1 allocation always exists; for every $n \ge 1$, a connected EF2 allocation always exists.

## Remarks

This EF1 notion removes only a good at an end of the envied interval, and the valuations are monotone set functions. [Is EF1](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-ef1.md) is another notion: it is for additive valuations of complete allocations and removes any good.

## Proof sketch

Discretize a moving-knife procedure. For $n = 2$ the discrete analogue of cut-and-choose gives EF1 (Proposition 3.2), and for $n = 3$ a discrete version of Stromquist's moving knives with careful tie handling yields EF1 (Theorem 4.3). For $n = 4$, a combinatorial argument based on Sperner's lemma on Kuhn's triangulation of a simplex of cut positions (Lemma 5.3) shows a fully labelled cell exists, giving an EF1 division. The EF2 result for all $n$ applies a discrete Sperner argument directly, where rounding each cut to a good boundary costs at most one good on each side of an envied interval.

## Sources

- V. Bilò, I. Caragiannis, M. Flammini, A. Igarashi, G. Monaco, D. Peters, C. Vinci, W. S. Zwicker, "Almost Envy-Free Allocations with Connected Bundles", ITCS 2019; Games and Economic Behavior 131 (2022), arXiv:1808.09406v2: Definitions 2.1 and 5.1, Proposition 3.2, Theorem 4.3, Lemma 5.3, Theorem 5.4 and Theorem 6.2.
