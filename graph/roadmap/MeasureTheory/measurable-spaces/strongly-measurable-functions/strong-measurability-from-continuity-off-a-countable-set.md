# Strong measurability from continuity off a countable set

Let $X$ be a topological space with a σ-algebra containing the open sets
and all singletons. Let $Y$ be a pseudometrizable topological space.
Assume at least one of $X$ and $Y$ is
[second countable](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md).

If $S\subseteq X$ has countable complement and $f:X\to Y$ is continuous
on $S$ in its relative topology, then $f$ is
[strongly measurable](strongly-measurable.md) on $X$.

## Sources

- Mathlib, [`ContinuousOn.stronglyMeasurable_of_countable_compl`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L849-L862).
