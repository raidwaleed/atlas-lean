# A marked-coordinate bijection preserving the pre-removal graph test

Let $k\ge3$, put $d=k-1$ and let $X$ be a nonnegative real solution of $\mathrm{ISO}(d)$ for finite nonempty simple undirected graphs $G,H$ on $U,V$. For $\bar a\in U^d$ and $\bar b\in V^d$ let $p=\{(a_j,b_j):1\le j\le d\}$, counting repeated pairs only once. Then

$$
X_p>0\quad\Longrightarrow\quad (G,\bar a)\equiv_C^{ < k}(H,\bar b).
$$

In other words, player II can play forever in the weak bijective $k$-pebble game from $p$. If $|p|=d$, player I first marks a pair $e$ for removal. Otherwise no pair is marked. Player II must choose one bijection $f:U\to V$ before player I chooses any $u\in U$.

For every possible choice, the set $p\cup\{(u,f(u))\}$ must be an injective partial matching preserving adjacency and nonadjacency **before** removal. In particular, when $e=(x,y)$ is marked, $u=x$ must hold exactly when $f(u)=y$, even though equality is not an edge. After this test the new position is $(p\setminus\{e\})\cup\{(u,f(u))\}$ if a pair was marked and $p\cup\{(u,f(u))\}$ otherwise.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Sherali–Adams levels for graph isomorphism](real-levels.md)
- [Weak bijective pebble equivalence](../pebble-games/weak-bijective-game.md)

## Proof depends on

- [Common positive blocks for all tuple move relations](common-positive-blocks-for-all-tuple-move-relations.md), for matching replacement classes and preserving atomic graph type.

## Sources

The marked-coordinate strategy is derived here. For the weak game and its relation to the relaxation:

- M. Grohe and M. Otto, *Pebble Games and Linear Equations*, *Journal of Symbolic Logic* 80(3) (2015), 797–844 (not read; unverified).
