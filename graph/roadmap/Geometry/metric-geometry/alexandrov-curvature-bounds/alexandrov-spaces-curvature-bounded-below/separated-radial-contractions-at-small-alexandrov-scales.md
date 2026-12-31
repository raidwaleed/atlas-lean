# Separated radial contractions at small Alexandrov scales

Let $(X,d)$ be a geodesic metric space, $p\in X$, and $\kappa\in\mathbb R$.
Suppose every quadruple in an open neighborhood $U$ of $p$ satisfies four-point comparison from below
at curvature $\kappa$, with distances measured in $X$. Write $\overline B(z,s)=\{x\in X:d(z,x)\le s\}$.

There is an $r_0>0$ depending only on $\kappa$ and the neighborhood of $p$ such that the following holds
for every $0 < r < r_0$. Fix $q\in X$ at distance $r$ from $p$ and a number $0 < \alpha < 1/8$.
For each $x\in B=\overline B(p,2r)$ choose any minimizing segment from $q$ to $x$. Let $T(x)$ be the
point on that segment at distance $\alpha d(q,x)$ from $q$, with $T(q)=q$.

For every such choice,

$$
T(B)\subseteq\overline B(q,3\alpha r)\subseteq B,\qquad
 d(T(x),T(y))\ge\frac{\alpha}{2}d(x,y)\quad(x,y\in B).
$$

The fraction $\alpha$ measures the distance retained from $q$. The estimate is a lower bound on distances
between images and requires no continuity of the segment choices.

## Depends on

- [Geodesic metric space](../../geodesics-in-metric-spaces/is-geodesic-space.md)
- [Geodesic segment](../../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Four Point Comparison](../four-point-comparison/four-point-comparison.md)

## Proof depends on

- [Point-on-side comparison from four-point comparison](point-on-side-from-four-points.md), applied in the neighborhood with its restricted metric
- [Comparison Angle](../four-point-comparison/comparison-angle.md)
- [Admissible comparison angles](../four-point-comparison/model-angle-defined.md)
- [Symmetry of the comparison angle](../four-point-comparison/angle-formulas-bounds-and-symmetries/comparison-angle-comm.md)
- [Nonnegativity of the model angle](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-nonneg.md)
- [Model angle](../four-point-comparison/model-angle.md), for the constant-curvature cosine law
- [Upper bound on a model angle](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-le-pi.md)
- [Derivative of the model sine](../derivatives-of-model-trigonometry/has-deriv-at-model-sin.md)
- [Zero angle for a degenerate triangle with opposite side equal to the difference of the adjacent lengths](../degenerate-model-angles-and-the-real-line/model-angle-abs-sub-eq-zero.md)

## Sources

- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf),
  Russian Math. Surveys 47:2 (1992), Lemma 5.9, p. 19 (not read; unverified), and §§7.3–7.6, pp. 23–25 (not read; unverified),
  especially Lemmas 7.4–7.5 and the initial case in §7.6 (not read; unverified), for the comparison and angular packing setting.
- The lower distance estimate for arbitrary choices of minimizing segments is derived here.
