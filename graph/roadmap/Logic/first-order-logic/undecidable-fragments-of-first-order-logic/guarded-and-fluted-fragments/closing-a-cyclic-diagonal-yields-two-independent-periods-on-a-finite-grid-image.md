# Closing a cyclic diagonal yields two independent periods on a finite grid image

Let $X$ be a finite nonempty set with binary relations $R,U$. Suppose every point has both an $R$-successor and a $U$-successor. Suppose also that whenever $aRb$ and $aUc$, some $d\in X$ satisfies $bUd$ and $cRd$.

There are positive integers $p,q$ and a map $g:\mathbb N^2\to X$ such that for all $i,j\in\mathbb N=\{0,1,\ldots\}$,

$$
\begin{aligned}
g(i,j)\,R\,g(i+1,j),&\qquad g(i,j)\,U\,g(i,j+1),\\
g(i+p,j)&=g(i,j)=g(i,j+q).
\end{aligned}
$$

No value of $g(0,0)$ is prescribed. For every grid tiling system $\mathcal C=(C,H,V)$ and every labeling $\ell:X\to C$ satisfying

$$
aRb\implies (\ell(a),\ell(b))\in H,\qquad aUb\implies (\ell(a),\ell(b))\in V
$$

for all $a,b\in X$, the pullback $\ell\circ g$ is a periodic tiling of $\mathbb N^2$ for $\mathcal C$ with horizontal period $p$ and vertical period $q$. If $C$ is empty, no such labeling exists.

## Depends on

- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)

## Proof depends on

- [Successors with square completion give grids and pullback tilings](successors-with-square-completion-give-grids-and-pullback-tilings.md)

## Sources

- The result is derived here. For the definitions of a tiling system, a tiling and periodicity only: I. Pratt-Hartmann and L. Tendera, *The fluted fragment with transitive relations*, Annals of Pure and Applied Logic 173(1) (2022), article 103042, arXiv:2006.11169v1, Section 4, p. 28 (not read; unverified).
