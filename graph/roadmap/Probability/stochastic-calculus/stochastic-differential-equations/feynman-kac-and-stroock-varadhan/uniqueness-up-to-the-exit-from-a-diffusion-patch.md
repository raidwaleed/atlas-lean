# Uniqueness up to the exit from a diffusion patch

Let $a,c$ be bounded continuous symmetric positive semidefinite diffusion
matrices on $[0,\infty)\times\mathbb R^d$, $d\ge1$. Suppose the zero-drift
problem for $c$ is well-posed. Fix $s\ge0$, $x\in\mathbb R^d$, $h>0$,
and suppose $a=c$ for $s\le t\le s+h$ and $|y-x|\le h$. Put

$$
\tau=(s+h)\wedge\inf\{t\ge s: |X_t-x|\ge h\},
\qquad \inf\varnothing=\infty.
$$

Under any solution for $(0,a)$ from $(s,x)$, the pair
$(\tau,X_{\cdot\wedge\tau})$ has the same law as under the solution
for $(0,c)$ from $(s,x)$.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Centered continuation kernel for a diffusion](centered-continuation-kernel-for-a-diffusion.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Optional stopping for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [A probability law at every input](../../../kernels/markov-kernels/a-probability-law-at-every-input.md)
- [A probability measure composed with a Markov kernel](../../../../MeasureTheory/optimal-transport/wasserstein-distances/bind.md)
- [Integrals against a measure composed with a kernel](../../../../MeasureTheory/optimal-transport/wasserstein-distances/integral-bind.md)
- [Measurability of a parameter-dependent kernel integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [Jointly continuous evaluation](../../../../Topology/function-spaces/continuous-maps-and-evaluation/jointly-continuous-evaluation.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Constant times are stopping times](../../../martingales/stopping-times-and-martingale-problems/constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](../../../martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [The maximum of two stopping times is a stopping time](../../../martingales/stopping-times-and-martingale-problems/maximum-of-two-stopping-times.md)
- [Martingales indexed by a preordered set](../../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Expansion

Keep the original path through $\tau$, then add a centered continuation
drawn at $(\tau,X_\tau)$ to the exit position. Test the parts of the
martingale increment before and after the cut separately. Recomputing
the cut on the joined path must give the original time.

## Sources

The argument is derived here.
