# Dyadic approximation of Lévy extrema at an exponential time

Let $X=(X_t)_{t\ge 0}$ be a real Lévy process starting at zero, with càdlàg paths.
Let $T$ have density $q e^{-qt}$ on $t>0$, where $q>0$, and suppose $\sigma(T)$ is
independent of $\sigma(X_t:t\ge 0)$. For integers $n\ge 0$ put $h_n=2^{-n}$,
$N_n=\lfloor T/h_n\rfloor$ and $r_n=e^{-qh_n}$.

For each $n$, the sampled process $(X_{kh_n})_{k\ge 0}$ is a random walk with independent
increments of common law that of $X_{h_n}$. It is independent of $N_n$, and
$\mathbb P(N_n=k)=(1-r_n)r_n^k$ for every integer $k\ge 0$.
Almost surely, for both $\varepsilon\in\{1,-1\}$,

$$
\max_{0\le k\le N_n}\varepsilon X_{kh_n}
\ \uparrow\ \sup_{0\le t\le T}\varepsilon X_t
\qquad(n\to\infty),
$$

where the maximum runs over integers. The supremum includes the terminal value $X_T$
with the indicated sign.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Partial sums of a random walk](../../random-walks/drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)
- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
- [Exponential law](../../stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Natural-valued floor and ceiling](../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Maximum of a nonempty finite set](../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Distribution function of the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [The coordinate σ-algebra on Skorokhod space](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)
- [Integration of bounded functions of independent variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/integral-comp-eq-integral-integral-of-in.md)
- [Measurability of pointwise limits](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Absolute continuity of a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/with-density-absolutely-continuous.md): the law of the horizon is absolutely continuous with respect to Lebesgue measure.
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): a singleton has length zero.
- [Removing a subset of finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/finite-measure-difference.md): subtract the distribution function values at the two endpoints, which have zero mass.
- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): on the real axis the complex exponential agrees with the real one.
- [Natural powers of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md): with real exponent $-qh_n$, obtain $e^{-qkh_n}=r_n^k$.
- [A geometric measure on the number of failures](../../distributions/discrete/the-geometric-law-counting-failures-before-succe/a-geometric-measure-on-the-number-of-failures.md): $N_n$ counts failures, while $N_n+1$ counts trials.
- [Intersecting a set with one that contains almost all of it](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/intersection-with-a-relatively-conull-set.md): changing a path on a common null event preserves the probabilities used in independence.
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): events agreeing almost surely with members of $\sigma(X_s:s\ge0)$ are closed under countable unions.
- [Continuity of a càdlàg process at an independent time with diffuse law](../../convergence-of-measures/skorokhod-space/continuity-at-an-independent-time-with-diffuse-law.md): the terminal value agrees almost surely with the left limit.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): $[0,T]$ is compact for every finite horizon.
- [Càdlàg functions are bounded on compact sets](../../convergence-of-measures/skorokhod-space/cadlag-compact-image-is-bounded.md): bound the sampled values for both signs.
- [Existence of suprema in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md): the signed path ranges have finite suprema.
- [When powers in an ordered field tend to zero](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md): the mesh $(1/2)^n$ tends to zero.
- [Convergence criterion for monotone real sequences](../../../Analysis/sequences-and-series/limits-of-real-sequences/monotone-convergence.md): the nested grids give nondecreasing bounded maxima.
- [Strictly ordered limits give an eventual strict inequality](../../../Topology/ordered-topological-spaces/eventually-lt.md): if a signed path value exceeded the limiting maximum, the approximating grid values would eventually exceed their own maxima.

## Expansion

Formalize the two endpoint arguments separately. For $t<T$, round up to
an eventually admissible grid point and use right continuity. At $T$,
round down and use continuity at the independent horizon.

## Sources

- The dyadic approximation is derived here. For the exponential horizon and extrema conventions: [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9 (Theorem 45.7 and Corollary 45.8, p. 341)][sato1999levy] (not read; unverified).

[sato1999levy]: https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf
