# Optional quadratic variation of a compensated count

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},P)$ be a filtered probability space with a right-continuous filtration containing all null sets at time zero. Let $N$ be an adapted, nondecreasing, integer-valued càdlàg process starting at zero, finite almost surely at each finite time, with every jump of size one. Suppose its compensator $A$ is continuous: $A$ is adapted, nondecreasing, starts at zero and makes $M=N-A$ a local martingale.

The formalization goals are local square integrability of $M$, bounded variation of its paths on bounded time intervals, and the following identity for its optional quadratic variation:

$$
[M]_t=N_t,\qquad t\ge0.
$$

Here local square integrability means that along a sequence of stopping times increasing almost surely to infinity the stopped processes are square-integrable martingales.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Function of bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Quadratic covariation of semimartingales](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Càdlàg functions tend to their strict left limits](../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)
- [Semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md)
- [Almost sure equality of entire paths](../../stochastic-processes/indistinguishable-processes/almost-sure-equality-of-entire-paths.md)

## Proof depends on

- [Change of variables for functions of finite variation](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/change-of-variables-for-finite-variation-functions.md) for $F(x)=x^2$.
- [Positive integer multiples in the real line](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)
- [Squared jumps of a unit count minus a continuous path](squared-jumps-of-a-unit-count-minus-a-continuous-path.md): take $n=N$ and $a=A$ pathwise.
- [Localization of a local martingale with bounded jumps](../../martingales/stopping-times-and-martingale-problems/localization-of-a-local-martingale-with-bounded-jumps.md): take $K=1$.
- [Quadratic variation of a finite variation process](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/quadratic-variation-of-a-finite-variation-process.md): the variation of $M$ on $[0,t]$ is at most $N_t+A_t$.

## Expansion

Formalize the three steps on a common event of probability one. First
pass from finite counts at each integer time to finite counts on every
bounded interval. Use continuity of the compensator to control the exit
jump in the localization and to identify the squared jumps in the
optional quadratic variation. No bound on the expected unstopped count
is needed.

## Sources

- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [Appendix A, Lemmas A.1 and A.2, p. 265, especially (136) and the continuous-compensator case (138)](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=73); §§3.1–3.3, pp. 206–211, for conventions.
