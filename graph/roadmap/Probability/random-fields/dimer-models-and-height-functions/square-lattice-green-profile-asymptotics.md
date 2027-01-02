# Logarithmic asymptotics of the square-lattice Green profile

Let $L=\mathbb Z+i\mathbb Z$ with the positive graph Laplacian $(\Delta_L g)(z)=4g(z)-g(z+1)-g(z-1)-g(z+i)-g(z-i)$, and let $\delta_0$ be $1$ at $0$ and $0$ elsewhere. There are a function $g:L\to\mathbb R$ with $\Delta_Lg=\delta_0$ and a constant $c_0$ such that

$$
g(z)=-\frac{1}{2\pi}\log|z|+c_0+O\bigl(|z|^{-2}\bigr)\qquad(|z|\to\infty).
$$

In particular $g(z)-g(z-a)\to0$ as $|z|\to\infty$ for every $a\in L$. One such $g$ is $-a/4$, where $a(z)=\sum_{n\ge0}\bigl(\mathbb P(S_n=0)-\mathbb P(S_n=z)\bigr)$ is the potential kernel of simple random walk $(S_n)$ on $L$ started at $0$; it satisfies $\frac14\sum_{|e|=1}a(z+e)-a(z)=\delta_0(z)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Eventual domination by one constant](../../../Analysis/asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md): the constant in the error bound is independent of direction.
- [Even-time return probability on the square lattice](../../random-walks/recurrence-and-walks-on-graphs-and-groups/simple-random-walk-return-sums/plane-return-even.md): use the walk convention in the statement, not the return formula.
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [The uniform distribution on a finite set](../../random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/uniform.md)
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md): the positive stencil at $2\varepsilon=1$.

## Proof depends on

- [Fourier representation of the square-lattice potential kernel](square-lattice-potential-kernel-by-fourier-integration.md): fix the sign and the factor $-1/4$ relating the Green function to the walk kernel.
- [A cutoff that rises from zero to one](../../../Analysis/calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md): apply the transition to $2-4|\xi|^2$.
- [Smoothness of the one-sided exponential](../../../Analysis/calculus-in-normed-spaces/smooth-maps/smoothness-of-the-one-sided-exponential.md)
- [Regularity of a composite](../../../Analysis/calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of a pointwise reciprocal](../../../Physics/physical-cosmology/binary-pulsar-timing/derivative-of-a-pointwise-reciprocal.md)
- [Regular part of the inverse square-lattice symbol](regular-part-of-the-inverse-square-lattice-symbol.md): bound the remainder after subtracting the cutoff singularity.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Inverse-square decay of planar Fourier coefficients at an isolated singularity](../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/inverse-square-decay-at-an-isolated-singularity.md): the oscillating part of the remainder has inverse-square decay.
- [Logarithmic growth of a radial cosine integral in the plane](../../../Analysis/harmonic-analysis/fourier-transform/logarithmic-growth-of-a-radial-cosine-integral.md): the radial integral supplies $2\pi\log|z|$ before normalization.
- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Bochner integral of a difference](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): bound the change of the norm under a fixed shift.
- [Real logarithm of a quotient](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md)
- [Derivative of the logarithm of absolute value on each half-line](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Locally polynomial maps have all differentiability orders](../../../Analysis/calculus-in-normed-spaces/smooth-maps/smoothness-of-polynomial-maps/locally-polynomial-maps-have-all-differentiabili.md): the squared radius is polynomial.
- [Almost everywhere strong measurability on a measurable set of continuity](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): restrict to the complement of the exceptional points.
- [Lebesgue measure of a half-open box](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [A global big-O bound preserves integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Bochner integral under almost everywhere equality](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md)

## Expansion

Formalize the subtraction of the cutoff singularity and the resulting
constant term. Compare the sign, mesh and coefficient of the logarithm
with Lemma 12, equation (3), of Kenyon. Compare the ordinary partial sums,
the factor relating the two Laplacians and the order of the error with
Propositions 4.4.2 and 4.4.3 and Theorem 4.4.4 of Lawler and Limic.

## Sources

- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), Lemma 12, equation (3), p. 13 (not read; unverified), for the normalization by the positive graph Laplacian; it cites A. Stöhr, "Über einige lineare partielle Differenzengleichungen mit konstanten Koeffizienten III", *Mathematische Nachrichten* 3 (1954), 330–357, as listed there (not read; unverified)
- G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*, Cambridge Studies in Advanced Mathematics 123, Cambridge University Press, 2010, Section 4.4.1, Propositions 4.4.2 and 4.4.3 and Theorem 4.4.4 (not read; unverified), for the potential kernel in two dimensions

The main result is derived here.
