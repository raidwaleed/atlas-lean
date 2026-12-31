# The neutral balance equations have at most one probability solution

Let $V$ be a set of $N\ge1$ vertices and let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$. Suppose that $W$ has a [global source](fixation-probabilities-on-a-graph-with-a-global-source.md) $s$: every vertex can be reached from $s$ along edges $(i,j)$ with $w_{ij}>0$. Then the real solutions $\pi\in\mathbb R^V$ of

$$
\pi_i\sum_{j\in V}w_{ji}=\sum_{j\in V}w_{ij}\,\pi_j\qquad(i\in V)
$$

form a space of dimension at most $1$. So at most one solution is a probability vector.

## Depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md), for global sources

## Proof depends on

- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- A square matrix and its transpose have the same rank (`Matrix.rank_transpose` in Mathlib)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
