# Exact occupation measures of closed shear strains

Fix a period $T>0$, a rate bound $S>0$ and an excursion cap $R\ge0$.
A closed shear strain is a Lipschitz function $F:[0,T]\to\mathbb R$ with
$F(0)=F(T)=0$, $|F'|\le S$ almost everywhere and $\max F-\min F\le R$.
Its occupation measure records time, not a fraction of the period:

$$
\mu_F(E)=|\{t\in[0,T]:F(t)\in E\}|
$$

for Borel $E\subseteq\mathbb R$, where $|\cdot|$ denotes Lebesgue measure.

A finite positive Borel measure $\mu$ on $\mathbb R$ equals $\mu_F$ for such a strain
if and only if either $\mu=T\delta_0$ or there are $a\le0\le b$ with $0<b-a\le R$ such that

$$
\mu(\mathbb R)=T,\qquad \mu(\mathbb R\setminus[a,b])=0,\qquad
\mu(E)\ge\frac{2}{S}|E\cap[a,b]|\quad\text{for every Borel set }E.
$$

In the second case the support is exactly $[a,b]$ and $b-a\le ST/2$.
For any such interval of width strictly less than $ST/2$, the excess above
$\frac{2}{S}\mathbf 1_{[a,b]}(z)\,dz$ can be any positive measure on $[a,b]$
of mass $T-2(b-a)/S$. In particular, when $R>0$ the excess can be a point mass
or an atomless measure carried by a Lebesgue-null set. When $R=0$ the only strain is zero.

## Depends on

- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Positive mass in every neighbourhood](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md)

## Proof depends on

- [Lipschitz functions are the absolutely continuous functions with bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/lipschitz-with-iff-absolutely-continuous.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Hausdorff measure bound for a Lipschitz image](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-measure-bound-for-a-lipschitz-image.md)
- [One-dimensional Hausdorff measure on the real line](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-measure-real.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)

## Expansion

Separate the lower bound for two crossings from the interval mass criterion for a single Lipschitz quantile traversal. Include endpoint atoms and singular continuous excess in the realization problem.

## Sources

The occupation criterion and the examples are derived here. The reference concerns only the circle Fourier convention in the diffusion problem.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162 (not read; unverified).
