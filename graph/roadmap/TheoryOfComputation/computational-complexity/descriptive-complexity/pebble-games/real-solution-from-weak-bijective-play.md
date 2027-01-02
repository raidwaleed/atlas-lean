# A real solution of level $k-1$ from weak bijective play

Let $k\ge2$ be an integer and let $G,H$ be finite nonempty simple undirected graphs on $U,V$ with $G\equiv_C^{<k}H$, that is, player II can play forever from the empty position in the
[weak bijective $k$-pebble game](weak-bijective-game.md). Let $\sim$ be the [equivalence of tuples](extension-counts-in-the-weak-bijective-game.md) of length at most $k-1$ by this game. For a set
$p\subseteq U\times V$ with $s\le k-1$ elements write $p=\{(u_i,v_i):1\le i\le s\}$ and put

$$
X_p=\begin{cases}1/\#\{\bar w\in V^s:\bar u\sim\bar w\}&\text{if }\bar u\sim\bar v,\\0&\text{otherwise.}\end{cases}
$$

The value does not depend on the order of the pairs, and $X$ is a solution of the [system $\mathrm{ISO}(k-1)$](../isomorphism-relaxations/real-levels.md) for $G,H$ in nonnegative rational numbers. In
particular this system has a real solution.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Weak bijective $k$-pebble equivalence](weak-bijective-game.md)
- [Extension counts in the weak bijective game](extension-counts-in-the-weak-bijective-game.md), for the relation $\sim$
- [Sherali–Adams levels for graph isomorphism](../isomorphism-relaxations/real-levels.md)
- [Continuity and compatibility equations](../isomorphism-relaxations/level-equations.md)

## Proof depends on

- [Extension counts in the weak bijective game](extension-counts-in-the-weak-bijective-game.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844; arXiv:1204.1990v3, §5.1.2, equations (10)–(12), pp. 34–35 (not read; unverified):
  background, for values of this kind.
- The statement in this form and its proof are derived here.
