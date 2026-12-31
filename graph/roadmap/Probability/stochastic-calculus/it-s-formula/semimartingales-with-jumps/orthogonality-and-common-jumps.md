# Predictable orthogonality and common jumps

Let $M$ and $N$ be real càdlàg local martingales starting at zero for the same right-continuous, complete filtration on a probability space. Assume they are semimartingales and locally square-integrable: each can be stopped along a sequence of stopping times increasing almost surely to infinity so that each stopped process is a square-integrable martingale. Use pure discontinuity in the form $[M]^c=[N]^c=0$, where the superscript denotes the continuous part of optional quadratic variation. Almost surely, every nonzero jump of either process is positive. Write $\Delta M_s=M_s-M_{s-}$ and similarly for $N$.

Write $\langle M,N\rangle$ for the predictable compensator of $[M,N]$. Assume it exists and is unique up to indistinguishability: it is predictable, càdlàg, starts at zero, has finite variation on bounded intervals and makes $[M,N]-\langle M,N\rangle$ a local martingale.

Then the optional covariation satisfies, almost surely for all $t\ge 0$,

$$[M,N]_t=\sum_{0<s\le t}\Delta M_s\,\Delta N_s.$$

The following are equivalent:

- $M$ and $N$ are predictably orthogonal: $\langle M,N\rangle$ is indistinguishable from zero.
- $[M,N]$ is indistinguishable from zero.
- Almost surely there is no $s>0$ at which both $M$ and $N$ jump.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales](../../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md) and [localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Semimartingales](semimartingale.md) and [their quadratic covariation](quadratic-covariation-of-semimartingales.md)
- [The predictable σ-algebra](../../../stochastic-processes/the-predictable-sigma-algebra/generators-of-the-predictable-sigma-algebra.md)
- [Bounded variation on a set](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Indistinguishability](../../../stochastic-processes/indistinguishable-processes/almost-sure-equality-of-entire-paths.md)

## Proof depends on

- [An almost everywhere convergent subsequence from convergence in measure](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md), for the three partition sums at a fixed time.
- [Left limits of càdlàg paths](../../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md), for increments across individual jumps.
- [The integral identity for conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md), for the stopped expectations.
- [Integration of nonnegative real functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md) and [vanishing almost everywhere at integral zero](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md).
- [Countable conjunctions of almost sure statements](../../../bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md)

## Sources

- The equivalence is derived here using the compensator characterization above.
- For optional covariation and its continuous part: A. Eberle, *Stochastic Analysis*, University of Bonn, November 1, 2019, §6.3, Definition 6.18, Corollary 6.19 and (6.38) (not read; unverified).
- For the unit-jump setting and the orthogonality hypothesis: P.-A. Meyer, *Démonstration simplifiée d’un théorème de Knight*, Séminaire de probabilités (Strasbourg) 5 (1971), 191–195, Theorem 2′, p. 195 (not read; unverified).
