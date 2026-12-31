# Monotonicity of the spherical exponential average in the radius

Let $M\ge 1$ be an integer, give $\mathbb R^M$ its Euclidean norm $\|\cdot\|$, and write $x\cdot z$ for the dot product. Let $\sigma$ be the [uniform law](../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md) on the unit sphere $\mathbb S=\{\theta\in\mathbb R^M:\|\theta\|=1\}$. For $M=1$ it gives mass $1/2$ to each of $-1$ and $1$.

For every $z\in\mathbb R^M$, the function

$$
r\longmapsto\int_{\mathbb S}e^{r\,\theta\cdot z}\,d\sigma(\theta)
$$

is nondecreasing on $[0,\infty)$. Its value at $r$ is the average of $e^{x\cdot z}$ at radius $r$, that is, the integral of $x\mapsto e^{x\cdot z}$ against the image of $\sigma$ under $\theta\mapsto r\theta$. For $r=0$ this image is the unit mass at $0$, and the value is $1$.

## Depends on

- [Sphere Law](../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md): the uniform law on the unit sphere.

## Proof depends on

- [Total mass of the sphere measure of a Haar measure](../../../MeasureTheory/haar-measure/total-mass-of-the-sphere-measure-of-a-haar-measure.md): the sphere measure in terms of volumes.
- [Haar measure of a dilate](../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md): invariance of Lebesgue measure under $x\mapsto -x$.
- [Convexity of the real exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/convex-on-exp.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, proof of (2.10). Locators refer to [arXiv:1204.5115v1](https://arxiv.org/abs/1204.5115v1), the version read, where this is the proof of Lemma 1, p. 6. The source compares the radii $\sqrt M$ and $s\sqrt M$ for $1\le s\le\sqrt{1+\delta}$, with $\delta>0$ and $z$ arbitrary.
