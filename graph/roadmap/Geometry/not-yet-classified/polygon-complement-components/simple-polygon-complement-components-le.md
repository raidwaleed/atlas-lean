# The complement of a simple polygon has at most two connected components

Let
$v_0,\ldots,v_{n-1}$ be vertices in $\mathbb R^2$, indexed modulo $n$, and write
$E_i=[v_i,v_{i+1}]$ for the closed edge to the next vertex. Suppose $n\ge3$ and
$v_i\ne v_{i+1}$ for every $i$. For distinct $i,j$, suppose that $E_i\cap E_j=\{v_j\}$
if $j=i+1$, that $E_i\cap E_j=\{v_i\}$ if $i=j+1$, and that $E_i\cap E_j=\varnothing$
otherwise. Then the subspace $\mathbb R^2\setminus\bigcup_{i=0}^{n-1}E_i$ has at most two
connected components.

## Proof sketch

In the slab decomposition proof named under *Sources*, rotate the plane (a homeomorphism) so that the vertices have distinct $x$-coordinates. The vertical lines through the vertices cut the complement of the polygon into trapezoids, some of them unbounded or degenerate. Walk once around the polygon and record the trapezoids immediately to the left of the walker; these are the trapezoids labelled *left*. Where the walk turns back at a vertex, the side away from the wedge between the two edges also contains the trapezoid across the vertical line through that vertex, and it is recorded there too. Consecutive trapezoids in this walk are equal or share part of a vertical wall, so the left trapezoids lie in one connected component. Symmetrically, so do the right ones. Every trapezoid is labelled left or right, so the complement has at most two connected components.

## Sources

- J. Erickson, *Simple Polygons* (2023), §1.2, Lemma ≤2, p. 3.
- J. Erickson, *Computational Topology*, lecture notes, University of Illinois, 2023, Chapter 1 (Simple polygons), <https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/01-simple-polygons.pdf>: Section 1.2, Lemma $\le 2$ and its proof by the slab decomposition and the left/right labelling of trapezoids
