# The first exponential remainder of retained heat for a parallelogram

Let $P\subset\mathbb R^2$ be a nondegenerate parallelogram with side lengths $a\ge b>0$ and smaller angle $0 < \theta\le\pi/2$ in radians. Fix $\kappa>0$. For the initial temperature $\mathbf 1_P$ use the heat semigroup on the whole plane, with $u_t=\kappa\Delta u$. There is no boundary condition on the edges of $P$. For $t>0$ define

$$
u(x,t)=\int_P\frac{1}{4\pi\kappa t}\exp\!\left(-\frac{|x-y|^2}{4\kappa t}\right)dy,
\qquad H(t)=\int_P u(x,t)\,dx.
$$

The reading $H(t)$ uses ordinary area, without division by $|P|$. Equivalently, $H(t)=\mathbb E|P\cap(P+Z)|$ for a centered planar Gaussian displacement $Z$ with covariance $2\kappa t I$.

Put

$$
A=ab\sin\theta,\qquad B=2\sqrt{\kappa/\pi}\,(a+b),\qquad
C=\frac{4\kappa}{\pi}\left(1+\left(\frac\pi2-\theta\right)\cot\theta\right).
$$

In the decomposition

$$
H(t)=A-B\sqrt t+Ct+R(t),
$$

the remainder $R(t)$ is strictly positive for all sufficiently small $t>0$, and

$$
\lim_{t\downarrow 0}-t\log R(t)=\frac{b^2\sin^2\theta}{4\kappa}.
$$

This includes rectangles and equal side lengths.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md) at time $\kappa t$ for the generator $\Delta$.
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md) for planar area.
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Short-time heat convolution for data of Gaussian growth](short-time-heat-convolution-for-gaussian-growth-data.md) at time $2\kappa t$ for the generator $\Delta/2$.
- [The heat kernel has total mass one](../integral-heat-kernel.md) and [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) for exchanging the spatial averages.
- [Area of a fundamental parallelogram](../../../../special-functions/elliptic-functions/fundamental-parallelograms-of-complex-lattices/area-of-fundamental-parallelogram.md) for the overlap.
- [Integration against the heat kernel is a Gaussian expectation](../../gaussian-smoothing/integral-heat-kernel-mul.md) applied to the continuous function $z\mapsto |P\cap(P+z)|$.
- [One-dimensional marginal of the standard Gaussian](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/sheppard-formula/map-inner-std-gaussian.md) and [Mean absolute value of a standard normal variable](../../../../../Probability/stochastic-calculus/bipower-variation-jump-robust-realized-quadratic/integral-abs-gaussian-real.md)
- [The radial factor in the plane integral](../../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md) for the mixed moment and Gaussian tail.
- [The logarithm grows more slowly than every positive power](../../../../asymptotic-analysis/growth-rates-and-asymptotic-scales/logarithm-is-little-o-of-every-positive-power.md) for the logarithmic limit.

## Expansion

Write the overlap in coordinates along the two unit edge directions. Separate the polynomial contribution from the corrections where one or both side lengths are exceeded. Compare their distances from the origin and bound the weighted Gaussian tail outside a circle.

## Sources

The retained-heat expansion and its remainder are derived here. For the planar heat equation, convolution and product Gaussian kernel: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, PDF © 2026, §3.2.4, (3.2.18), (3.2.20), (3.2.22) and (3.2.24), printed p. 111 (not read; unverified).
