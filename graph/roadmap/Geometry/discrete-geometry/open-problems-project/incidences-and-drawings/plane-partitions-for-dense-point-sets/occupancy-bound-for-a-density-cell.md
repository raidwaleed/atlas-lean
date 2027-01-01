# Occupancy bound for a cell in the density grid

Let $P$ be an [$\alpha$-dense](density-of-a-planar-point-set.md) set of $n$ distinct plane points in general position, scaled so that its minimum pair distance is $1$. For an integer $k\geq 3\alpha^2$, set $n_0=\lceil12k^2/\alpha^2\rceil$ and suppose $n\geq n_0$. Enclose $P$ in a square of side $\alpha\sqrt n$ divided into $k^2$ congruent square cells. Use grid coordinates with no site on a cell boundary. Each cell contains at most $2\alpha^2n/k^2$ sites.

The same bound holds more generally. Let $\alpha>0$ be a real number, let $P$ be a set of $n$ plane points at pairwise distances at least $1$, and let $k\geq 3\alpha^2$ be an integer with $n\geq\lceil12k^2/\alpha^2\rceil$. Divide a square of side $\alpha\sqrt n$, with sides parallel to the coordinate axes, into $k^2$ congruent closed square cells. Each cell contains at most $2\alpha^2n/k^2$ points of $P$, those on its boundary included. The square need not contain $P$.

## Proof sketch

A cell of side $L=\alpha\sqrt n/k$ has a concentric square of side $L+1$ containing the radius-$1/2$ disks centered at its sites. Their interiors are disjoint. Repeating this finite packing in a tiling by copies of the larger square bounds its area fraction by the planar disk-packing density $\pi/(2\sqrt3)$. Hence the number of sites is at most $(2/\sqrt3)(L+1)^2$. Since $L\geq\sqrt{12}$, this is at most $2L^2=2\alpha^2n/k^2$.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:4, equation (3), the grid placement, and Lemma 8. The packing bound is the equal-disk density bound used there.
