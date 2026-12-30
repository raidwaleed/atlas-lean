# Portmanteau: convergence on sets with null boundary

Let $S$ be a topological space with a σ-algebra containing its open sets. Suppose that for every
closed $F \subseteq S$ there are continuous functions $f_n : S \to [0,1]$, $n \in \mathbb N$,
equal to $1$ on $F$ and converging pointwise to the indicator of $F$.

Let $L$ be a filter on a set $I$. Suppose probability measures $\mu_i$ on $S$, $i \in I$,
[converge weakly](weak-convergence-by-real-tests.md) along $L$ to a probability measure $\mu$.
For any $A \subseteq S$ whose boundary $\partial A$ satisfies $\mu(\partial A)=0$, one has

$$
\mu_i(A) \longrightarrow \mu(A) \quad\text{along }L.
$$

Here the values on arbitrary sets are outer measures; $A$ need not be measurable.

## Sources

- Mathlib, `MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto` in `Mathlib.MeasureTheory.Measure.Portmanteau`.
