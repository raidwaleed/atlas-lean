# Uniform angular packing by iterated separated images

Let $X$ be an Alexandrov space of curvature at least $\kappa\in\mathbb R$ and finite Hausdorff dimension
$n\ge1$. Fix $p\in X$ and write $A(x,y)$ for the comparison angle of curvature $\kappa$ at $p$ with
endpoints $x,y$. All comparison angles below must be admissible.

For $\varepsilon>0$ let $c_1,\ldots,c_k$ be a finite family in $X\setminus\{p\}$ with
$A(c_j,c_l)>\varepsilon$ whenever $j\ne l$. If $0 < \varepsilon < \pi$, put
$\alpha=\sin(\varepsilon/2)/16$. Then

$$
k\le (2/\alpha)^n.
$$

If $\varepsilon\ge\pi$, then $k\le1$. These bounds do not require a strainer.

In particular, for integers $n\ge1$ and $0\le m\le n$, one may take any $\delta>0$ and

$$
N=\begin{cases}
\lfloor(2/\alpha)^n\rfloor+1,&0 < \varepsilon < \pi,\\
2,&\varepsilon\ge\pi.
\end{cases}
$$

If $(a_i,b_i)_{i=1}^m$ is an $(m,\delta)$-strainer at $p$ and the separated family also satisfies

$$
\min\{A(c_j,a_i),A(c_j,b_i)\}>\frac{\pi}{2}-\delta
\qquad(1\le i\le m,\ 1\le j\le k),
$$

then $k < N$. For $m=0$ the extra conditions are empty. The same bound holds for $m=n$.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Dimension as a critical exponent](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension/dimension-as-a-critical-exponent.md), for Hausdorff dimension
- [Comparison Angle](../four-point-comparison/comparison-angle.md)
- [Admissible comparison angles](../four-point-comparison/model-angle-defined.md)
- [Comparison strainers at a point](comparison-strainers.md)

## Proof depends on

- [Metric Hopf–Rinow (Cohn–Vossen) theorem](../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/metric-hopf-rinow-cohn-vossen.md)
- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md)
- [Existence of angles under a lower curvature bound](angles-in-curvature-bounded-below.md), for monotonicity upon shortening two segments
- [Model angle](../four-point-comparison/model-angle.md), for the cosine law
- [Derivative of the model sine](../derivatives-of-model-trigonometry/has-deriv-at-model-sin.md)
- [Upper bound on a model angle](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-le-pi.md)
- [Separated radial contractions at small Alexandrov scales](separated-radial-contractions-at-small-alexandrov-scales.md)
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Hausdorff measure](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Positive Hausdorff measure bounds dimension from below](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/dimension-lower-bound-from-positive-measure.md)
- [Monotonicity of Hausdorff dimension](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension-monotonicity.md)

## Sources

- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf),
  Russian Math. Surveys 47:2 (1992), Lemma 5.9, p. 19 (not read; unverified), and §§7.3–7.6, pp. 23–25 (not read; unverified),
  especially Lemmas 7.4–7.5 and the initial case in §7.6 (not read; unverified), for the strainer and angular packing setting.
- The uniform bound independent of a strainer and the resulting choice of $N$ are derived here.
