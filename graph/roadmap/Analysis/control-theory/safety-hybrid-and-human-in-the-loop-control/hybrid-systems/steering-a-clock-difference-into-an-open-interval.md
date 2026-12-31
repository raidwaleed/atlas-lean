# Steering a clock difference into an open interval

In a linear stochastic hybrid system with independent mean-one exponential delays, choose a reference variable $r$ and use differences $x_i-r$. Choose a nonempty group of these differences, one of them distinguished as $u$. Let $l,h$ be rational affine functions of differences outside the group.

There is a finite block of locations with an exit, slopes in $\{1,2\}$, no resets and exactly one enabled edge at every valuation in every location. When entered with $l<h$, it exits with $l<u<h$ almost surely after finitely many steps. All differences outside the group stay fixed, and all those in the group undergo the same net change. These relations hold on **every** completed passage. The entry values and the positive interval width may depend measurably on the past delays: the event of entering with $l<h$ at a finite step and never exiting has probability zero. Entry at step $n$ must be decided from the first $n$ delays, before the next draw.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Mean of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md): rate one gives the prescribed mean.
- [Filtration of the first $n$ observations](../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md): the draw with index $n$ is not among the first $n$ delays.

## Proof depends on

- [Partial sums of i.i.d. exponential clocks tend to infinity](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-sum-clock-infinite-pi.md): pair each delay with a constant dummy choice. On one event of probability one the sum diverges even after removing any finite prefix.
- [Borel σ-algebra of a countable product of second-countable spaces](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md): use the coordinate product on finite delay histories and on the full sequence.
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): affine comparisons give Borel events.
- [Pasting two measurable maps on a measurable set](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md): combine the finitely many updates on the guard sets. In particular the current distance to an endpoint, set to zero when unused, is measurable in the history.
- [Markov property of i.i.d. coordinates](../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/set-lintegral-infinite-pi-coord.md): integrate the next delay out of the two comparison indicators below, with the past distance as the nonnegative parameter.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): with constant one this gives the probabilities of the comparisons.
- [Tail probability of the unit exponential law](../../../../Probability/nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-martingale-remainder-and-bootstrap/measure-real-ioi.md): for distance $d\ge0$, crossing the near endpoint strictly has probability $e^{-d}$.
- [Closed tail probability of the unit exponential law](../../../../Probability/nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-martingale-remainder-and-bootstrap/measure-ici.md): the probability of a delay at least $d+\delta$ is $e^{-(d+\delta)}$.
- [The memoryless property characterizes the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): $e^{-(d+\delta)}=e^{-\delta}e^{-d}$.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): bound a miss at a crossing by the larger event using the fixed width lower bound $\delta$.
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md): take $e^{-\delta}$ outside the integral over histories.
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): sum over disjoint possibilities for the step of a given crossing.
- [Order comparison of real exponentials](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/insulated-interval/order-comparison-of-real-exponentials.md): $e^{-\delta}<1$ for $\delta>0$.
- [Powers of a real number of absolute value less than one](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-sequence-limit.md): use the ratios $e^{-\delta}$ for repeated misses and $1/2$ for the width thresholds.
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): take the union of the null events over entry steps and width thresholds.

## Expansion

Use a test location with every slope one, so its delay changes no difference. After the delay use the following partition, also at the end of each moving step:

- $u\le l$: go up;
- $u>l$ and $u\ge h$: go down;
- $u>l$ and $u<h$: exit.

This partition works even for invalid bounds. Clear positive denominators in all guards. Going up means slope two for the group variables and one for the reference and all other variables. Going down interchanges one and two. Thus in a moving step the whole group adds or subtracts exactly the delay. In particular a move past the far endpoint reverses the direction instead of committing an erroneous update.

Fix an entry step and restrict to histories with $h-l\ge\delta=2^{-m}$ for a fixed natural $m$. A crossing is a moving step with delay strictly greater than the distance $d$ to the near endpoint. A run of steps in one direction must cross in finite time almost surely by divergence of the clock sums. A crossing either exits or misses by reaching or passing the far endpoint.

For the $j$th crossing, $j\ge1$, consider each index $n$ at which the block is still moving with exactly $j-1$ earlier crossings. This condition, the entry and width restrictions, and $d$ are known before draw $T_n$. On these histories a miss at this draw requires $T_n\ge d+\delta$, whereas crossing requires just $T_n>d$. Integrating the two tails gives a miss probability at most $e^{-\delta}$ times the crossing probability at index $n$, including the history restrictions in both events. Sum over $n$: the $j$th crossing can occur only once, and requires all earlier crossings to have missed. Thus the probability of $j$ successive misses is at most $e^{-j\delta}$. Nonexit requires infinitely many misses outside the null event of a finite clock sum. Every positive width exceeds some $2^{-m}$; no common lower bound over successive calls is required.

## Sources

- The result is derived here.
