# Formal multilinear series

Let $E,F$ be topological modules over a semiring $K$, with commutative addition, continuous addition and continuous multiplication by each fixed scalar. A formal multilinear series from $E$ to $F$ is a family indexed by natural numbers $n$, whose term of degree $n$ is a continuous $K$-multilinear map from $n$ copies of $E$ to $F$.

## Idea

No evaluation or convergence is required. Substituting the same vector in every slot is a later step that turns a coefficient into a homogeneous expression.

## Statements

- [A coefficient in each multilinear degree](a-coefficient-in-each-multilinear-degree.md) (`FormalMultilinearSeries`)

## In Mathlib

- [Building each multilinear coefficient from a scalar times multiplication](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Analytic/OfScalars.lean#L42 "FormalMultilinearSeries.ofScalars") (`Analytic/OfScalars`)
