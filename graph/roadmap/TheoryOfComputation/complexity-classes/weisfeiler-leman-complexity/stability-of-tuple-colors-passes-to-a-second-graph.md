# Stability of tuple colors passes to a second graph that shares a color k + 1 rounds later

Let $k\ge1$ and let $G$ and $H$ be [finite simple graphs](graph.md) with vertex sets $V(G)$ and $V(H)$; they may have the same vertex set. Let $T=(\{G\}\times V(G)^k)\sqcup(\{H\}\times V(H)^k)$ be the disjoint union of the two sets of $k$-tuples, and for an element $x$ of $T$ let $c_r(x)$ be the [round-$r$ Weisfeiler–Leman color](tuple-color-2.md) of its tuple in its own graph. Let $s\ge0$ be such that any two tuples in $V(G)^k$ with the same round-$s$ color have the same round-$(s+1)$ color. Nothing of this kind is assumed for $H$.

Suppose that some tuple in $V(G)^k$ and some tuple in $V(H)^k$ have the same round-$(s+k+1)$ color. Then:

1. $G$ and $H$ have the same [histogram of round-$r$ colors](tuple-histogram.md) for every $r\ge0$;
2. any two elements of $T$ with the same round-$s$ color have the same round-$r$ color for every $r\ge s$.

The $k$ additional rounds are used to replace the $k$ entries of the tuples one after the other.

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [`k`-dimensional Weisfeiler–Leman tuple coloring](tuple-color-2.md)
- [Tuple histogram](tuple-histogram.md)

## Proof depends on

- [Equal tuple colors at the next round are given by a bijection of replacement vertices](tuple-colors-and-bijections-of-replacement-vertices.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
