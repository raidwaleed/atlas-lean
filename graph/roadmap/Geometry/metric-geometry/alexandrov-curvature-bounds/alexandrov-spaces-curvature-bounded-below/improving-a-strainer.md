# Improving the tolerance of a strainer nearby

Let $X$ be an Alexandrov space of curvature at least $\kappa\in\mathbb R$. Let $m\ge1$ be an integer and $0<\delta<1/(8m)$. If $p\in X$ has an $(m,\delta)$-strainer, then for every neighborhood $U$ of $p$ and every $\eta>0$ there is a point $q\in U$ with an $(m,\eta)$-strainer.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Comparison strainers at a point](comparison-strainers.md)

## Proof depends on

- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md), for the four-point comparison in the whole space
- [Metric Hopf–Rinow (Cohn–Vossen) theorem](../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/metric-hopf-rinow-cohn-vossen.md), for minimizing segments and compact closed balls
- [Point-on-side comparison from four-point comparison](point-on-side-from-four-points.md)
- [Model Angle zero left](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-zero-left.md) and [Model Angle of ne zero](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-of-ne-zero.md), the cosine laws for $\kappa=0$ and $\kappa\ne0$
- [Model Angle add eq pi](../degenerate-model-angles-and-the-real-line/model-angle-add-eq-pi.md), for the angle at a midpoint

## Expansion

The proof uses only the pages listed above and no page on dimension. It replaces the $m$ pairs one after the other. The map of the distances to the points $a_1,\dots,a_m$ is open near $p$, by a minimization on a compact ball, so one distance can be changed by a small amount while the others stay fixed. The ends of the segment to the new point are an exactly straight pair at its midpoint. The angles between this pair and another pair differ there from $\pi/2$ by an error that only depends on how straight the other pair is, so the errors do not add up in the iteration. No further steps need pages. It remains to compare the proof with Theorem 5.4 and Corollary 5.7 of the source.

## Sources

- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf), Russian Math. Surveys 47:2 (1992), §5, Theorem 5.4 and its proof, pp. 17–19, Corollary 5.7, p. 18, Lemma 5.9, p. 19 (explosions), and its use in the proof of Lemma 6.4, p. 21.
