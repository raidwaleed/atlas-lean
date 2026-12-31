# Laplace transform of an independent geometric sum

Let $Y_1,Y_2,\ldots$ be independent, identically distributed nonnegative
real random variables. Let $K$ be independent of the whole sequence, with
$\Pr(K=k)=(1-r)r^k$ for $k=0,1,\ldots$, where $0<r<1$.
Put $S_0=0$ and $S_k=Y_1+\cdots+Y_k$ for $k\ge1$.
For every real $s\ge0$, writing $a(s)=\mathbb E[e^{-sY_1}]$, one has

$$
\mathbb E[e^{-sS_K}]
=\sum_{k=0}^{\infty}(1-r)r^k a(s)^k
=\frac{1-r}{1-r a(s)}.
$$

The term for $k=0$ is $1-r$. No finite moment of $Y_1$ is required.

## Depends on

- [A geometric measure on the number of failures](../../distributions/discrete/the-geometric-law-counting-failures-before-succe/a-geometric-measure-on-the-number-of-failures.md): the success probability is $1-r$ and $K$ counts failures.
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Change of variables formula for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): equal laws give equal transforms.
- [Functions of disjoint blocks of independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md): separate $S_{k-1}$ from $Y_k$ for $k\ge2$, and the count indicator from the transform of $S_k$ for $k\ge1$.
- [Moments from generating functions and Laplace–Stieltjes transforms](moments-from-generating-functions-and-laplace-stieltjes-transforms.md): iterate the product rule for independent sums to get $a(s)^k$.
- [Regularity of the real exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/cont-diff-exp.md): the exponential is continuous.
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): finite addition and the exponential test are Borel measurable.
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): at zero the series gives $e^0=1$.
- [Derivative of the real exponential](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md): the derivative equals the exponential.
- [The real exponential function is strictly positive](../../../Biology/biochemistry/molecular-foundations/two-state-unfolding-model/equilibrium-constant-pos.md): the derivative is positive.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): for $x,s\ge0$ compare $e^{-sx}$ with $e^0$.
- [Monotonicity of the integral almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): integrate the bound by one to obtain $a(s)\le1$.
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): integrate the indicators of $\{K=k\}$ and of the whole space.
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md): the constant one is an integrable bound for the exponential tests and their restrictions to count events.
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md): integrate the countable sum indexed by $k$ on the events $\{K=k\}$.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): identify the nonnegative integrals with real expectations for these bounded nonnegative variables.
- [The integral of a product of independent functions](../../foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md): factor the expectation of $\mathbf 1_{\{K=k\}}e^{-sS_k}$.
- [Sum of a geometric series](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the ratio $r a(s)$ lies in $[0,1)$.

## Expansion

Formalize the countable mixture, treating the empty sum separately rather
than counting the successful trial as another summand.

## Sources

Derived from the finite-sum product rule and integration of nonnegative series.
