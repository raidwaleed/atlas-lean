# Restarting the space-time process of a diffusion

Let $P$ solve the zero-drift Stroock–Varadhan problem from $(s,x)$
for a bounded continuous diffusion matrix $a$ in dimension $d\ge1$.
Let $\sigma\ge s$ be a bounded stopping time for the raw canonical
filtration. A regular conditional law of $(X_{\sigma+v})_{v\ge0}$
given $\mathcal B_\sigma$ exists. For $P$-almost every history $\omega$,
put $u=\sigma(\omega)$. Under the conditional law of the shifted path
$Y$, the law of $(Y_{(t-u)^+})_{t\ge0}$ solves the problem for $(0,a)$
from $(u,X_u(\omega))$.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Stopped values at stopping times with countably many values](../../../martingales/stopping-times-and-martingale-problems/stopped-values-at-countably-valued-stopping-times.md): item 1, for the stopping-time sigma-algebra.
- [Regular conditional distribution (measure-valued family)](../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Martingale problems](../../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [A countable bounded-pointwise core of the graph suffices for a martingale problem](../../../markov-chains/martingale-problems/countable-bounded-pointwise-graph-core-for-marti.md)
- [From a countable stopped-path test family to the full martingale problem](../../../markov-chains/martingale-problems/from-a-countable-stopped-path-test-family-to-the-full-martingale-problem.md)
- [Existence of measure-valued regular conditional distributions given a sub-σ-algebra](../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution-2.md)
- [Polish spaces](../../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Completeness for uniform convergence on compact sets](../../../foundations/complete-compact-convergence.md)
- [Second countability of the compact-open topology](../../../foundations/second-countable-compact-open.md)
- [Second-countable topological space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Jointly continuous evaluation](../../../../Topology/function-spaces/continuous-maps-and-evaluation/jointly-continuous-evaluation.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Martingales indexed by a preordered set](../../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [The compact-open topology](../../../../Topology/function-spaces/compact-open-topology/the-compact-open-topology.md)
- [A set is dense iff it meets every nonempty basis element](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)

## Expansion

Adjoin the deterministic clock to the state. For a countable core,
approximate the compactly supported tests together with all their
derivatives through order two on fixed balls. Check that the shifted
clock follows its deterministic trajectory under the conditional law.
Uniqueness is not assumed.

## Sources

The argument is derived here.
