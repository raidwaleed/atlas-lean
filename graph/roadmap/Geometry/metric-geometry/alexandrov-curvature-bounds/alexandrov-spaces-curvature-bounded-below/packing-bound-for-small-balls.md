# Packing bound for small balls in an Alexandrov space

Let $X$ be an [Alexandrov space](alexandrov-space-curvature-bounded-below.md) of curvature at least $\kappa\in\mathbb R$ and let $n=\dim_HX$ be its Hausdorff
dimension, which is finite. Put $r_\kappa=1/\sqrt{|\kappa|}$ for $\kappa\ne0$ and $r_0=\infty$. Write $|xy|$ for the distance and $\bar B(x,R)$ for the closed balls.

1. **Contraction.** Let $x\in X$, $0<R<\infty$ with $R\le r_\kappa$, and $0<\lambda\le1$. For every $y\in\bar B(x,R)$ choose a minimizing segment from $x$ to $y$,
   and let $y_\lambda$ be its point at distance $\lambda|xy|$ from $x$. Then

    $$
    |y_\lambda z_\lambda|\ge\frac\lambda4\,|yz|\qquad\text{for all }y,z\in\bar B(x,R).
    $$

2. **Packing.** Let $p\in X$, $0<r<\infty$ with $r\le r_\kappa/3$, and $0<\eta\le2$. If $S\subseteq\bar B(p,r)$ and $|yz|\ge\eta r$ for all different $y,z\in S$, then $S$ is
   finite with at most

    $$
    \left(\frac{48}\eta\right)^n
    $$

    elements.

The bound in 2 depends neither on the point $p$ nor on the radius $r$. It does not use that $n$ is an integer.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Hausdorff dimension as a critical exponent](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension/dimension-as-a-critical-exponent.md)

## Proof depends on

- [Metric Hopf–Rinow (Cohn–Vossen) theorem](../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/metric-hopf-rinow-cohn-vossen.md), for minimizing segments
- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md)
- [Existence of angles under a lower curvature bound](angles-in-curvature-bounded-below.md), for the monotonicity of the comparison angles
- [Model Angle of ne zero](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-of-ne-zero.md) and [Model Angle zero left](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-zero-left.md), the cosine laws of the model planes, for the comparison with Euclidean triangles
- [Mass distribution principle for a diameter bound](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/mass-distribution-diameter-bound.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
