# Right continuation of a filtration is idempotent

Let $I$ be a [partially ordered set](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
with its [order topology](../../../Topology/ordered-topological-spaces/order-topology-and-interval-bases/the-topology-generated-by-open-rays.md).
On a measurable space $(\Omega,\mathcal A)$ let $\mathcal G$ be a
[filtration](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md),
that is, a family of [σ-algebras](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
contained in $\mathcal A$ and increasing with $i\in I$.
Using [neighbourhoods](../../../Topology/topological-spaces/neighbourhood-filters-and-limits/the-neighbourhood-filter-of-a-point.md)
in the order topology, define its right continuation $R\mathcal G$ by

$$
(R\mathcal G)_i=
\begin{cases}
\displaystyle\bigcap_{j>i}\mathcal G_j & \text{if every neighbourhood of }i\text{ meets }\{j:j>i\},\\
\mathcal G_i & \text{otherwise}.
\end{cases}
$$

Applying this rule twice gives the same filtration as applying it once:

$$
R(R\mathcal G)=R\mathcal G.
$$

## Sources

- The mathlib Community, *mathlib4*, [`MeasureTheory.Filtration.rightCont_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L354-L372), with [`MeasureTheory.Filtration.rightCont`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L271-L287) for the definition.
