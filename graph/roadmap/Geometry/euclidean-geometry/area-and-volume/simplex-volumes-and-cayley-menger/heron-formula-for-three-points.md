# Heron's formula for the convex hull of three points

Let $p_0,p_1,p_2\in\mathbb R^2$ be any three points, collinear or not, and let $a,b,c$ be real numbers with

$$
a^2=\lVert p_0-p_1\rVert^2,\qquad b^2=\lVert p_0-p_2\rVert^2,\qquad c^2=\lVert p_1-p_2\rVert^2 .
$$

Put $s=(a+b+c)/2$. Then the Lebesgue measure of the convex hull of $p_0,p_1,p_2$ is

$$
\sqrt{s(s-a)(s-b)(s-c)} .
$$

In particular this holds when $a,b,c\ge0$ are the three distances.

## Remarks

This is the case $n=2$ of the [Cayley–Menger formula for the volume of a simplex](cayley-menger-volume-formula.md). For a triangle with noncollinear vertices in a real inner product space of any dimension, see [Heron’s formula from three side lengths](../area-of-a-triangle-and-heron-s-formula/heron-area-formula.md).

## Sources

- The Mathlib Community, *Mathlib*, [Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Triangle.lean#L76 "Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub"), for noncollinear vertices (not read; unverified). The identity for the Lebesgue measure, with collinear points, is derived here.
