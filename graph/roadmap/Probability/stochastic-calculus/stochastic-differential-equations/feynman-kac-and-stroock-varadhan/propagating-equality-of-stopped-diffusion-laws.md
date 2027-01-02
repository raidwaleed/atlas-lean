# Propagating equality of stopped diffusion laws

Let $a$ be a bounded continuous diffusion matrix in dimension $d\ge1$.
Fix $0\le s<T$ and $R,h>0$. Suppose that from every $(u,y)$ with
$s\le u<T$ and $|y|<R$, all solutions for $(0,a)$ give the same law to
$(\rho,X_{\cdot\wedge\rho})$, where

$$
\rho=(u+h)\wedge\inf\{t\ge u:|X_t-y|\ge h\}.
$$

Then for each $|x|<R$, all solutions from $(s,x)$ give the same law to
$(\theta,X_{\cdot\wedge\theta})$, where

$$
\theta=T\wedge\inf\{t\ge s: |X_t|\ge R\}.
$$

Empty hitting sets have infimum $\infty$.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Restarting the space-time process of a diffusion](restarting-the-space-time-process-of-a-diffusion.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Stopped values at stopping times with countably many values](../../../martingales/stopping-times-and-martingale-problems/stopped-values-at-countably-valued-stopping-times.md): item 1, for the stopping-time sigma-algebra.
- [Regular conditional distribution (measure-valued family)](../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Jointly continuous evaluation](../../../../Topology/function-spaces/continuous-maps-and-evaluation/jointly-continuous-evaluation.md)
- [Measurability of a parameter-dependent kernel integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [A probability law at every input](../../../kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Constant times are stopping times](../../../martingales/stopping-times-and-martingale-problems/constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](../../../martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Expansion

Iterate the local stop from each new position, also stopping at
$\theta$. Transfer probability-one statements between the two laws
only on the sigma-algebra of the common stopped history. Use uniform
continuity of each path to rule out infinitely many steps before the cap.

## Sources

The argument is derived here.
