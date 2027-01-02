# Locally constant functions

A function $f$ from a topological space $X$ to a type $Y$ is locally constant when the preimage under $f$ of every subset of $Y$ is open in $X$.

## Idea

Equivalently every point has a neighbourhood on which $f$ is constant. Locally constant functions are continuous for any topology on $Y$, and on a connected space they are constant.

## Statements

- [Locally constant functions (`IsLocallyConstant`)](locally-constant-functions.md)

## In Mathlib

- [Locally constant functions into a topological algebra form a subalgebra of the continuous functions, via an algebra map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/ContinuousMap/LocallyConstant.lean#L54 "LocallyConstant.toContinuousMapAlgHom")
