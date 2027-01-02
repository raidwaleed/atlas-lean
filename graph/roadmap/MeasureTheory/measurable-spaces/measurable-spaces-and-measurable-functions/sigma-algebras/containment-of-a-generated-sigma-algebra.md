# Containment of a generated σ-algebra

Let $X$ be a set, $\mathcal S$ any family of subsets of $X$ and
$\mathcal M$ a [σ-algebra](measurable-space.md) on $X$. Write $\sigma(\mathcal S)$
for the smallest σ-algebra on $X$ containing every member of $\mathcal S$.
Then

$$
\sigma(\mathcal S)\subseteq\mathcal M
\quad\Longleftrightarrow\quad
\mathcal S\subseteq\mathcal M.
$$

No closure property is required of $\mathcal S$, which may be empty.

## Sources

- The mathlib Community, *mathlib4*, [`MeasurableSpace.generateFrom_le_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L354-L356), with [`MeasurableSpace.generateFrom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L329-L333) for the definition.
