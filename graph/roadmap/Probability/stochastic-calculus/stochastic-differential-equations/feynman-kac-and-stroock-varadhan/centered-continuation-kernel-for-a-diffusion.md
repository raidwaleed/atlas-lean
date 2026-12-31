# Centered continuation kernel for a diffusion

Let $c$ be a bounded continuous symmetric positive semidefinite diffusion
matrix on $[0,\infty)\times\mathbb R^d$, $d\ge1$. Suppose the zero-drift
Stroock–Varadhan problem for $c$ has exactly one solution $P_{u,y}$
from every $(u,y)$. On $W_d=C([0,\infty),\mathbb R^d)$ put

$$
K(u,y)=\operatorname{Law}_{P_{u,y}}\big((X_{u+v}-y)_{v\ge0}\big).
$$

Then $K$ is a Markov kernel from space-time to $W_d$ with their Borel
sigma-algebras.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [A probability law at every input](../../../kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Existence for the Stroock–Varadhan martingale problem with bounded continuous coefficients](existence-for-continuous-coefficients-by-approximation.md): item 1, with a fixed starting point.
- [A tight sequence with at most one weak subsequential limit converges](../../../markov-chains/martingale-problems/tight-laws-with-one-subsequential-limit.md)
- [The Borel σ-algebra of the space of probability measures](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Polish spaces](../../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Completeness for uniform convergence on compact sets](../../../foundations/complete-compact-convergence.md)
- [Second countability of the compact-open topology](../../../foundations/second-countable-compact-open.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [The compact-open topology](../../../../Topology/function-spaces/compact-open-topology/the-compact-open-topology.md)

## Expansion

Translate both the time and space arguments of $c$ so that the new
problem always starts at $(0,0)$. Apply tightness and identification
there. Weak continuity for the centered laws suffices for measurability;
no continuity theorem for a diffusion with measurable drift is needed.

## Sources

The argument is derived here.
