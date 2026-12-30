# Weak convergence of probability measures by real test functions

Let $S$ be a topological space with a σ-algebra containing its open sets. Give probability
measures on $S$ the topology induced by integration against all bounded continuous functions
$S \to [0,\infty)$. Let $L$ be a filter on a set $I$, and let $\mu$ and $\mu_i$ for $i \in I$
be probability measures on $S$. Then $\mu_i$ converges to $\mu$ along $L$ in this topology
if and only if, for every bounded continuous $f : S \to \mathbb R$,

$$
\int_S f\,d\mu_i \longrightarrow \int_S f\,d\mu \quad\text{along }L.
$$

## Sources

- Mathlib, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto` in `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`.
