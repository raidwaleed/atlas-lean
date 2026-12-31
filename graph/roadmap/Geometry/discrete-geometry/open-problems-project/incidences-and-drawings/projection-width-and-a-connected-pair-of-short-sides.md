# Projection width and a connected pair of short sides

Let $T$ be a nondegenerate triangle in the Euclidean plane with side lengths $a\le b\le c$, smallest interior angle $\alpha$ and smallest altitude length $h$. Each altitude length is the distance of a vertex from the line through the other two vertices.

For a unit vector $u$, the width in direction $u$ is the length of the projection onto the axis spanned by $u$. Writing $V$ for the three vertices, one has

$$
\max_{P\in V}\langle P,u\rangle-\min_{P\in V}\langle P,u\rangle\ge h.
$$

The two sides of lengths $a$ and $b$ together connect all three vertices and satisfy

$$
a\le b=\frac{h}{\sin\alpha}.
$$

When side lengths tie, any ordering of the three sides consistent with their lengths works.

## Depends on

- [The Euclidean plane](../../../euclidean-geometry/isometries-and-symmetry/classification-of-plane-isometries/plane.md)
- [Height above the opposite face](../../../euclidean-geometry/metric-simplices/altitudes-and-heights-of-simplices/height.md)

## Proof depends on

- [The cosine rule for three points](../../../euclidean-geometry/triangle-geometry/sides-and-angles/sine-and-cosine-rules-for-triangles/cosine-rule.md)
- [Sine is strictly increasing on its principal half-period](../../../../Analysis/special-functions/elementary-transcendental-functions/principal-real-arcsine/sine-is-strictly-increasing-on-its-principal-half-period.md)
- [Triangle area from a base and its height](../../../euclidean-geometry/area-and-volume/area-of-a-triangle-and-heron-s-formula/area-from-base-and-height.md)
- [Triangle area from two sides and the included angle](../../../euclidean-geometry/area-and-volume/area-of-a-triangle-and-heron-s-formula/area-from-two-sides-and-the-included-angle.md)
- [Planar determinant for Hippocrates' lunes](../../../euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md): the coordinate determinant.
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

- Compare twice the area with the width times the length of the perpendicular slice through a vertex of middle projection, allowing tied projections.

## Sources

- O. Aichholzer and D. Perz, *Triangles in the colored Euclidean plane*, 35th European Workshop on Computational Geometry (EuroCG 2019), extended abstract 10, Section 3, Theorem 3.1, p. 10:6 (not read; unverified), with Lemma 2.2, pp. 10:3–10:4 (not read; unverified), for the strip construction with three to six colours.
- The projection and side estimates in this form are derived here.
