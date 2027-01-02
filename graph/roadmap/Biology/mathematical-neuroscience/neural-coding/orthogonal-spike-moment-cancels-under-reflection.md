# Orthogonal spike moment cancels under reflection

On a probability space let $S\in\mathbb R^d$, $d\ge 1$, be a random stimulus with $E\|S\| < \infty$, and let $Y\in\{0,1\}$ indicate a spike. Suppose $S$ has the same law as $OS$ for every orthogonal matrix $O$. Let $w\in\mathbb R^d$ be nonzero and $N:\mathbb R\to[0,1]$ be Borel, with

$$
E[Y\mid\sigma(S)]=N(w\cdot S)\quad\text{almost surely},\qquad p=E[N(w\cdot S)]>0.
$$

For $s\in\mathbb R^d$ write

$$
P(s)=\frac{w\cdot s}{\|w\|^2}w,\qquad s_\perp=s-P(s),\qquad R(s)=2P(s)-s.
$$

Then $w\cdot s_\perp=0$ and $(R(s))_\perp=-s_\perp$. The component $S_\perp$ has finite first moment both unconditionally and given $Y=1$. The weighted vector $S_\perp N(w\cdot S)$ is integrable, and

$$
E[S_\perp\mid Y=1]=0,\qquad E[S_\perp N(w\cdot S)]=0.
$$

The cancellation concerns the component perpendicular to $w$, not the projection onto the filter line. For $d=1$ the perpendicular component is identically zero.

## Depends on

- [Spherical symmetry of a law](../consistency-of-the-spike-triggered-average/is-spherical.md)
- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) and [conditioning a measure on an event](../../../Probability/foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Orthogonal complement](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md) and [reflection in a subspace](../../../Geometry/euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/the-affine-isometry-reflecting-in-a-subspace.md)

## Proof depends on

- [Filter-line reflection fixes the spike-conditioned law](filter-line-reflection-fixes-the-spike-conditioned-law.md)
- [The stimulus law given a spike in a linear–nonlinear model](ln-spike-conditioned-stimulus-law.md) for expectations of integrable functions of the stimulus
- [Integrability by norm comparison](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Change of variables for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md) in each coordinate and [homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Sources

- E. J. Chichilnisky, A simple white noise analysis of neuronal light responses, Network: Comput. Neural Syst. 12 (2001), 199–213, equation (1) and the derivation that follows (not read; unverified). <https://doi.org/10.1080/713663221>
- The cancellation is derived here from reflection symmetry of the full conditional law.
