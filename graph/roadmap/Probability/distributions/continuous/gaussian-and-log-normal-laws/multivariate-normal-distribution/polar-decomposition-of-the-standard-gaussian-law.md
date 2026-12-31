# Polar decomposition of the standard Gaussian law

Let $M\ge 1$ be an integer, give $\mathbb R^M$ its Euclidean norm $\|\cdot\|$, and let $\sigma$ be the [uniform law](../../../../high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md) on the unit sphere $\mathbb S=\{\theta\in\mathbb R^M:\|\theta\|=1\}$. With $\lambda$ for Lebesgue measure on $\mathbb R^M$, it gives a Borel set $A\subseteq\mathbb S$ the mass

$$
\sigma(A)=\frac{\lambda(\{r\theta:0<r<1,\ \theta\in A\})}{\lambda(\{x\in\mathbb R^M:\|x\|<1\})}.
$$

For $M=1$ it gives mass $1/2$ to each of $-1$ and $1$.

Let $X$ be a standard Gaussian vector in $\mathbb R^M$, that is, a random vector whose coordinates are independent standard normal variables. Then $X\ne 0$ almost surely, the length $\|X\|$ and the direction $X/\|X\|$ are independent, and the direction has law $\sigma$. So the law of $X$ is the image of the product of the law of $\|X\|$ and $\sigma$ under $(r,\theta)\mapsto r\theta$.

## Depends on

- [Multivariate normal distribution](multivariate-gaussian.md): the standard Gaussian law.
- [Independent random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Sphere Law](../../../../high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md): the uniform law on the unit sphere.
- [Total mass of the sphere measure of a Haar measure](../../../../../MeasureTheory/haar-measure/total-mass-of-the-sphere-measure-of-a-haar-measure.md): the sphere measure and its total mass.

## Proof depends on

- [The standard Gaussian has a density](gaussian-density/std-gaussian-eq-with-density.md)
- [Polar coordinates for additive Haar measure](../../../../../Analysis/harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md)
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Sources

- P. Diaconis and D. Freedman, [*A dozen de Finetti-style results in search of a theory*](https://www.numdam.org/item/AIHPB_1987__23_S2_397_0/), *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 23 (1987), no. S2, 397–423: §1, p. 399, which writes every law on $\mathbb R^n$ that is invariant under orthogonal maps as the law of $R\Theta$, where the radius $R\ge 0$ and $\Theta$ are independent and $\Theta$ is uniform on the unit sphere, and §2, p. 403, for the direction of a vector of independent standard normal variables.
- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, proof of (2.10), for the standard Gaussian law and the sphere of radius $\sqrt M$. Locators refer to [arXiv:1204.5115v1](https://arxiv.org/abs/1204.5115v1), the version read, where this is the proof of Lemma 1, p. 6.
