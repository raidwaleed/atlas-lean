# A positive smoothing time maximally separates singular data in total variation

Let $d\ge 1$ be an integer. Suppose $q$ is a Borel probability measure on $\mathbb R^d$ carried by a Lebesgue-null Borel set $N$, meaning $q(N)=1$. For example, $N$ can be a compact $C^1$ submanifold of dimension less than $d$. No manifold or compactness assumption is required.

For every Borel probability measure $p$ on $\mathbb R^d$ absolutely continuous with respect to Lebesgue measure, the total variation distance satisfies

$$\mathrm{TV}(q,p)=\sup_{B\text{ Borel}}|q(B)-p(B)|=1.$$

In particular, let $X\sim q$ and $Z\sim\mathcal N(0,I_d)$ be independent. For every $t>0$, the forward Ornstein–Uhlenbeck marginal

$$q_t=\mathcal L\!\left(e^{-t}X+\sqrt{1-e^{-2t}}\,Z\right)$$

is absolutely continuous with respect to Lebesgue measure and satisfies $\mathrm{TV}(q,q_t)=1$. Thus even arbitrarily short positive smoothing leaves the data and the smoothed law at maximal total variation distance.

## Depends on

- [Domination of null sets](../../../../MeasureTheory/absolute-continuity-densities/absolute-continuity-of-measures/domination-of-null-sets.md): absolute continuity with respect to Lebesgue measure.
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md): the supremum over events.
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md): the time and noise normalization.

## Proof depends on

- [Total variation distance between probability measures is at most one](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-le-one.md): the upper bound in the event convention.
- [The multivariate Gaussian density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md): the nondegenerate Gaussian at each fixed starting point.
- [Images in higher dimension](../../../../MeasureTheory/geometric-measure-theory/null-images-of-differentiable-maps/add-haar-image-eq-zero-of-finrank-lt-fin.md): nullity of the coordinate patches in the submanifold example.

## Related topics

- [Score and Hessian bounds along the forward process for compactly supported data](score-bounds-for-compactly-supported-data.md): stronger regularity of the density under compact support.

## Expansion

Separate absolute continuity of the positive-time marginal for an arbitrary starting law from the null-set test for maximal total variation.

## Sources

- V. De Bortoli, [*Convergence of denoising diffusion models under the manifold hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning Research (2022), Section 3 (not read; unverified), for the early-stopping question on lower-dimensional data. The total variation result is derived here.
