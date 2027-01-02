# Zone theorem for hyperplane arrangements

In an arrangement of n hyperplanes in fixed dimension d, the cells met by an additional hyperplane have, together with all their faces, total complexity O(n^{d-1}).

**Theorem (Edelsbrunner, Seidel and Sharir, 1993).** Let $d \ge 2$ be fixed, let $H$ be a set of $n \ge 1$ distinct hyperplanes in $\mathbb{R}^d$, and let $h \notin H$ be a hyperplane. A *cell* of $\mathcal{A}(H)$ is a connected component of $\mathbb{R}^d \setminus \bigcup H$, an open set. The *zone* of $h$ is the set of cells $C$ with $C \cap h \ne \emptyset$. For a cell $C$ let $\phi(C)$ be the number of faces of $\mathcal{A}(H)$, of all dimensions $0, \dots, d - 1$, contained in the closure of $C$. Then the sum of $\phi(C)$ over the cells of the zone is at most $c_d\, n^{d-1}$, with $c_d$ depending only on $d$. No general-position assumption on $H$ or $h$ is needed.

Cells that $h$ touches only on their boundary, for instance through a vertex, are not in the zone as defined. The same $O(n^{d-1})$ bound holds if they are included. Every such cell meets one of the two translates of $h$ at a sufficiently small distance $\varepsilon$ on either side, with $\varepsilon$ chosen so that neither translate belongs to $H$, and the theorem applies to each translate.

## Expansion

The proof is by induction on $d$ (and on $n$), for simple arrangements, to which a small perturbation reduces the general case. Fix a dimension $k$ and count the pairs $(f, C)$ of a zone cell $C$ and a $k$-face $f$ in its closure. Remove a hyperplane $g \in H$, apply induction, and count how the number of pairs with $f \not\subset g$ changes when $g$ is added back. It grows only where $g$ cuts a $k$-face $f$ of an old zone cell $C$ and both parts of $C$ belong to the zone. Then $h$ meets $C$ on both sides of $g$, so by convexity $g \cap h$ meets $C$: the section $C \cap g$ is a cell of the zone of $g \cap h$ in the $(d - 1)$-dimensional arrangement induced on $g$, and the new pair is charged to its $(k-1)$-face $f \cap g$, so that the increase is bounded inductively. (A new face on $g$ itself need not belong to this induced zone; for the lines $x = 0$, $x = 2$, $g : y = x$ and $h : y = 1$ the ray of $g$ with $x < 0$ bounds a zone cell but does not contain the point $g \cap h$.) Averaging over the choice of $g$ counts every pair $n - d + k$ times, once for each hyperplane that does not contain $f$, and yields a recurrence whose solution is $O(n^{d-1})$ for $k \ge 2$. For $d \ge 3$ the faces of dimensions $0$ and $1$ are then bounded by Euler's relation for each cell, and $d = 2$ is the zone theorem for lines. The argument also applies to arrangements of pseudohyperplanes.

Key unstated prerequisites needed before this node is ready for formalization:

- Faces of all dimensions of a hyperplane arrangement and their incidence with cells
- The zone theorem for line arrangements as the base case
- Averaging (backwards analysis) over the removed hyperplane and the induced arrangement on it
- Euler's relation for convex polyhedra, for the faces of dimensions $0$ and $1$ when $d \ge 3$

## Depends on

- [Zone theorem for line arrangements](../../arrangements-and-duality/zone-theorem-for-line-arrangements.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Proof depends on

- [Zone theorem for line arrangements](../../arrangements-and-duality/zone-theorem-for-line-arrangements.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Sources

- H. Edelsbrunner, R. Seidel and M. Sharir, "On the zone theorem for hyperplane arrangements", *SIAM Journal on Computing* 22(2) (1993), 418–429, [https://doi.org/10.1137/0222031](https://doi.org/10.1137/0222031) (main theorem, stated in the abstract).
