# Measure of a solid simplex

Let $S$ have $n+1$ affinely independent vertices ($n\ge 0$) in an affine space over a real inner product space, with its norm-induced distance and Borel $\sigma$-algebra. Its recursively defined volume equals the real value of the $n$-dimensional Euclidean Hausdorff measure of the convex hull of the vertices; conversion to a real number sends infinity to zero.

## Idea

The recursion starts from the vertices. Measure sees the filled-in simplex, boundary included, and uses the dimension of the simplex rather than that of the surrounding space.

## Statements

- [The convex hull has measure equal to simplex volume](simplex-volume-as-hausdorff-measure.md)
- [Lebesgue measure of a full-dimensional simplex](full-dimensional-simplex-volume.md) — the full-dimensional case.

## Background

- [Volumes of simplices](../volumes-of-simplices/README.md)
- [Euclidean Hausdorff measure](../euclidean-hausdorff-measure/README.md)

## In Mathlib

- [Base–height formula for the measure of the convex hull](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Geometry/Euclidean/Volume/MeasureSimplex.lean#L67 "Affine.Simplex.euclideanHausdorffMeasure_closedInterior")
