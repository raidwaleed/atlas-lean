# Localization of a local martingale with bounded jumps

Let $M$ be a real càdlàg local martingale starting at zero on a filtered
probability space with a right-continuous filtration containing all null
sets at time zero. Suppose $|M_t-M_{t-}|\le K$ for every $t>0$ almost
surely, with one exceptional set and a deterministic $K\ge0$.

Given any localizing sequence $(\tau_n)_{n\ge1}$ for which each
$M^{\tau_n}$ is a martingale, put

$$
\rho_n=\inf\{t\ge0:|M_t|>n\},\qquad
\sigma_n=\tau_n\wedge\rho_n,\qquad \inf\varnothing=\infty.
$$

Then $\sigma_n$ are stopping times increasing to infinity almost surely.
Each $M^{\sigma_n}$ is a square-integrable martingale, with
$|M^{\sigma_n}_t|\le n+K$ almost surely for all $t\ge0$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Filtrations and stopping times](filtrations-and-stopping-times.md)
- [Local martingales and localization](../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Martingales indexed by a preordered set](../martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Càdlàg functions tend to their strict left limits](../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)

## Proof depends on

- [Hitting times of open sets by right-continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-of-right-continuous-proc.md): use the open complement of $[-n,n]$.
- [Optional times are stopping times for a right-continuous filtration](optional-times-are-stopping-times-for-right-cont.md)
- [Constant times are stopping times](constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](minimum-of-two-stopping-times.md)
- [The maximum of two stopping times is a stopping time](maximum-of-two-stopping-times.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)
- [Greatest lower bounds under inclusion](../../../Analysis/sequences-and-series/limits-of-real-sequences/greatest-lower-bounds-under-inclusion.md)
- [Positive integer multiples in the real line](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)
- [Càdlàg functions are bounded on compact sets](../../convergence-of-measures/skorokhod-space/cadlag-compact-image-is-bounded.md)
- [Optional stopping for right-continuous martingales](optional-stopping-right-continuous.md): apply to $M^{\tau_n}$ at $s$ and $s\vee(t\wedge\rho_n)$ for $s\le t$.
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [The conditional expectation is measurable for the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/strongly-measurable-cond-exp.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Strongly measurable function](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md)
- [Continuity of the real ring operations](../../../Topology/topological-rings-fields/the-real-numbers-form-a-topological-ring/continuity-of-the-real-ring-operations.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Integrability on a finite-measure set from an almost everywhere bound](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/integrability-on-a-finite-measure-set-from-a-bound.md): apply to the square on the whole probability space.

## Expansion

Control the left limit at a finite exit time before adding the possible
jump. For the martingale identity, separate the event that the exit has
already occurred by the earlier observation time.

## Sources

Derived from bounded optional stopping and the bound on the exit jump.
