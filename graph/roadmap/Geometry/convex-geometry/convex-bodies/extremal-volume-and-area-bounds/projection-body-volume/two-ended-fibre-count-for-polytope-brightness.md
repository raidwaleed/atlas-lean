# Two-ended fibre count for polytope brightness

Let $n\ge2$ be an integer and let $K\subset\mathbb R^n$ be the convex hull of finitely
many points, with nonempty interior. Its facets $F\in\mathcal F$ are its faces of
dimension $n-1$. Write $A_F$ for the Euclidean $(n-1)$-volume of $F$ in its affine
hull and $v_F=A_F\nu_F$, where $\nu_F$ is the outward unit normal.

For a unit vector $u$, let $p_u$ be orthogonal projection onto $u^\perp$ and let
$b_K(u)$ be the Euclidean $(n-1)$-volume of $p_u(K)$. For almost every $y\in p_u(K)$,
the fibre $K\cap(y+\mathbb R u)$ is a nondegenerate closed segment. Its end in the
positive $u$ direction belongs to exactly one facet, with $\langle u,\nu_F\rangle>0$,
and its other end to exactly one facet, with $\langle u,\nu_F\rangle<0$.

For every unit $u$ the two counts give the same brightness:

$$
b_K(u)=\sum_{F\in\mathcal F}\max(\langle u,v_F\rangle,0)
=\sum_{F\in\mathcal F}\max(-\langle u,v_F\rangle,0)
=\frac12\sum_{F\in\mathcal F}|\langle u,v_F\rangle|.
$$

This includes directions parallel to a facet, whose projected $(n-1)$-volume is then zero.

## Depends on

- [Two measures of a shadow give the same projection body](shadow-measures-and-the-projection-body.md)
- [Faces of a convex polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Dimension of a polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)
- [A polytope has finitely many faces](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces-finite.md)
- [Transporting volume from vectors to points](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/transporting-volume-to-an-affine-space.md)

## Proof depends on

- [The convex hull of a finite set is compact](../../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)
- [Fourier–Motzkin elimination](../../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/fourier-motzkin-elimination.md)
- [Images in higher dimension](../../../../../MeasureTheory/geometric-measure-theory/null-images-of-differentiable-maps/add-haar-image-eq-zero-of-finrank-lt-fin.md)
- [Pushforward of Haar measure by an invertible linear map](../../../../../Analysis/harmonic-analysis/modulation-spaces-and-uncertainty/linear-pushforward-of-haar-measure.md)

## Expansion

Separate the projection factor of one facet from the exceptional fibres and the two endpoint counts.

## Sources

The result is derived here.
