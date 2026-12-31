# Successors with square completion give grids and pullback tilings

Let $R,U$ be binary relations on a nonempty set $X$, and let $\mathbb N=\{0,1,\ldots\}$. A grid map is a function $g:\mathbb N^2\to X$, not necessarily injective, such that for all $i,j\in\mathbb N$,

$$
g(i,j)\,R\,g(i+1,j),\qquad g(i,j)\,U\,g(i,j+1).
$$

A grid map exists if every point has both an $R$-successor and a $U$-successor and every pair of moves from a common point completes to a square: whenever $aRb$ and $aUc$, some $d\in X$ satisfies $bUd$ and $cRd$.

For any grid map $g$, even without these existence hypotheses, let $\mathcal C=(C,H,V)$ be a grid tiling system and let $\ell:X\to C$ satisfy, for all $a,b\in X$,

$$
aRb\implies (\ell(a),\ell(b))\in H,\qquad aUb\implies (\ell(a),\ell(b))\in V.
$$

Then $\ell\circ g$ is a tiling of $\mathbb N^2$ for $\mathcal C$. If $C$ is empty, no such labeling exists.

## Depends on

- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)

## Proof depends on

None.

## Sources

- The result is derived here. For the definitions of a tiling system, a tiling and periodicity only: I. Pratt-Hartmann and L. Tendera, *The fluted fragment with transitive relations*, Annals of Pure and Applied Logic 173(1) (2022), article 103042, arXiv:2006.11169v1, Section 4, p. 28 (not read; unverified).
