# Extension counts in the weak bijective game

Let $G,H$ be finite nonempty simple undirected graphs and $k\ge2$ an integer. Consider tuples of vertices of length at most $k-1$, each with all entries in one of the two graphs.
For tuples $\bar u,\bar v$ of the same length $s$ write $\bar u\sim\bar v$ if player II can play forever in the [weak bijective $k$-pebble game](weak-bijective-game.md) from the
position $\{(u_i,v_i):1\le i\le s\}$, on the graphs to which $\bar u$ and $\bar v$ belong, which may be the same graph. For $s=0$ there is one empty tuple for each graph. Write
$\bar ua$ for the tuple $\bar u$ with the additional last entry $a$.

1. The relation $\sim$ is an equivalence relation. If $\bar u\sim\bar v$, then $u_i=u_j$ if and only if $v_i=v_j$, and $u_i,u_j$ are adjacent if and only if $v_i,v_j$ are adjacent.
   If player II can play forever from a position, then also from each of its subsets.
2. Let $\bar u\sim\bar v$ have length $s\le k-2$. Then there is a bijection $f$ between the vertex sets of their graphs with $\bar ua\sim\bar vf(a)$ for all $a$. So for each
   equivalence class $\mathcal C$ of tuples of length $s+1$

    $$
    \#\{a:\bar ua\in\mathcal C\}=\#\{b:\bar vb\in\mathcal C\}.
    $$

3. Let $\bar u,\bar v$ have length $s\le k-2$ and let $\bar ua\sim\bar vb$. Then there is a bijection $f$ between the vertex sets of their graphs with $f(a)=b$ such that for all $a'$ we have
   $\bar ua'\sim\bar vf(a')$, and $a,a'$ are adjacent if and only if $b,f(a')$ are adjacent. So for each equivalence class $\mathcal C$ of tuples of length $s+1$

    $$
    \#\{a':a'\text{ adjacent to }a,\ \bar ua'\in\mathcal C\}=\#\{b':b'\text{ adjacent to }b,\ \bar vb'\in\mathcal C\}.
    $$

In 3 the tuples $\bar ua$ and $\bar vb$ may have the full length $k-1$. It is used there that player II learns which pair is marked before choosing the bijection.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Weak bijective $k$-pebble equivalence](weak-bijective-game.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844; arXiv:1204.1990v3, §5.1.2, equations (10)–(12), pp. 34–35 (not read; unverified):
  background, for such counts.
- The statement in this form and its proof are derived here.
