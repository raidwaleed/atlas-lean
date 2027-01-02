# Continuity of piecewise defined functions

Let $S$ be a subset of a topological space $X$ and let $f,g:X\to Y$, where $Y$ is a topological space. Suppose $f$ is continuous on $\overline S$, $g$ is continuous on the closure of $X\setminus S$, and $f(x)=g(x)$ for each $x$ on the boundary of $S$. The function equal to $f$ on $S$ and to $g$ outside $S$ is continuous on $X$.

## Idea

Only boundary points can be approached from both pieces. Agreement there lets the two continuity tests give a common boundary value, whether or not the boundary point belongs to the chosen piece.

## Statements

- [Gluing across the boundary of a set (`continuous_piecewise`)](gluing-across-the-boundary-of-a-set.md)

## In Mathlib

- [If $f$ is continuous on the closure of $S$ and equals $1$ on the boundary of $S$, its multiplicative indicator is continuous.](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Indicator.lean#L28 "continuous_mulIndicator")
