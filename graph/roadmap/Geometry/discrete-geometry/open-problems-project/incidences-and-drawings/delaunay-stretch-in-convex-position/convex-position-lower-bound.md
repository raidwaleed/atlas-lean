# Delaunay stretch of at least 1.5810 in convex position

There is a finite set $P$ in the plane for which all sites are vertices of the convex hull of $P$ and some Delaunay triangulation $T$ of $P$ has stretch factor at least $1.5810$. The construction chooses $T$ among the triangulations allowed at cocircular sites.

## Remarks

The source's claims beyond the statement above.

Bose et al. (§2, p. 123, immediately after Theorem 2) report two sizes for their construction: $18$ points suffice for stretch strictly above $\pi/2$, and $222$ suffice for stretch strictly above $1.5810$.

## Depends on

- [Sets containing a convex $n$-gon](../../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md), taking the whole set as the vertices.
- [Stretch factor of a Delaunay triangulation](stretch-factor.md), including the convention for cocircular sites.

## Proof depends on

- [A Delaunay triangulation of two sampled semicircles](two-sampled-semicircles-delaunay-triangulation.md), for convex position and the Delaunay property.
- [Shortest path between the marked points of two sampled semicircles](marked-points-of-two-sampled-semicircles.md), for the lower bound on the stretch factor at $N = 710$, $K = 129$, $h = 147/500$.

## Informally uses

- [Comparing a circular arc with a detour along a chord](arc-and-chord-comparison.md) (Observation 1), in the proof of Bose et al.

## Sources

- P. Bose, L. Devroye, M. Löffler, J. Snoeyink and V. Verma, *Almost all Delaunay triangulations have stretch factor greater than $\pi/2$*, Computational Geometry 44 (2011), 121–127, §1, p. 121 (choice of triangulation), and §2, pp. 122–123 (Observation 1, Figure 3, Theorem 2 and the sentence following it).
- The proof through the linked steps, with $N = 710$, $K = 129$ and $h = 147/500$ ($1422$ points), is derived here.
