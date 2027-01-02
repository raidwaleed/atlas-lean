# Identifying a parallelogram and diffusivity along arbitrary early sample times

Let $P$ be a nondegenerate parallelogram in $\mathbb R^2$ with side lengths $a\ge b>0$ and smaller angle $0 < \theta\le\pi/2$. The unknown constant diffusivity is $\kappa>0$. Heat evolves on the entire plane from $\mathbf 1_P$ by the semigroup for $u_t=\kappa\Delta u$, with neither absorbing nor reflecting edges. The unnormalized heat retained in $P$ at time $t>0$ is

$$
H(t)=\int_P\int_P\frac{1}{4\pi\kappa t}\exp\!\left(-\frac{|x-y|^2}{4\kappa t}\right)dy\,dx.
$$

For any sequence of positive times $t_j\to 0$, not necessarily monotone, the exact pairs $(t_j,H(t_j))$ determine $\kappa$ and $P$ up to Euclidean isometry, including reflection.

Specifically, the successive limits below exist, with $j\to\infty$ throughout:

$$
A=\lim_j H(t_j),\qquad
B=\lim_j\frac{A-H(t_j)}{\sqrt{t_j}},\qquad
C=\lim_j\frac{H(t_j)-A+B\sqrt{t_j}}{t_j}.
$$

Using these exact coefficients, set $R_j=H(t_j)-A+B\sqrt{t_j}-Ct_j$. The $R_j$ are eventually positive and the limit $\lambda=\lim_j(-t_j\log R_j)$ on that tail is strictly positive. Put

$$
X=\frac{A}{2\sqrt\lambda},\qquad Y=\frac{\sqrt\pi\,B}{2}-X.
$$

Both are positive. The angle is the unique solution in $(0,\pi/2]$ of

$$
\sin\theta+\left(\frac\pi2-\theta\right)\cos\theta
=\frac{\pi C\sqrt\lambda}{2Y}.
$$

The remaining parameters are

$$
\kappa=\frac{Y\sin\theta}{2\sqrt\lambda},\qquad
a=\frac{X}{\sqrt\kappa},\qquad b=\frac{Y}{\sqrt\kappa}.
$$

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md) at time $\kappa t$ for the generator $\Delta$.
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md) for the unnormalized reading.
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [The first exponential remainder of retained heat for a parallelogram](the-first-exponential-remainder-of-retained-heat-for-a-parallelogram.md) for the three coefficients and the fourth observable $\lambda$.
- [The logarithm grows more slowly than every positive power](../../../../asymptotic-analysis/growth-rates-and-asymptotic-scales/logarithm-is-little-o-of-every-positive-power.md) for the size of the remainder relative to powers of time.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for strict monotonicity up to the right angle.
- [The cosine rule for three points](../../../../../Geometry/euclidean-geometry/triangle-geometry/sides-and-angles/sine-and-cosine-rules-for-triangles/cosine-rule.md) for the shape determined by the two sides and their included angle.

## Expansion

Extract the coefficients in order before taking the logarithm of the residual. Separate the determination of the smaller angle, including the rectangle endpoint, from the reconstruction of the two lengths and the diffusivity.

## Sources

The identification formula is derived here. For the planar heat equation, convolution and product Gaussian kernel: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, PDF © 2026, §3.2.4, (3.2.18), (3.2.20), (3.2.22) and (3.2.24), printed p. 111 (not read; unverified).
