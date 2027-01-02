# Alternating multilinear maps

For modules over a semiring and an index type $I$, an alternating map from $I$-indexed families of vectors in $M$ to $N$ is a multilinear map that vanishes whenever two distinct indices carry the same vector.

## Idea

This definition does not rely on division by two. Swapping arguments and changing sign cannot by itself enforce vanishing in characteristic two.

## Statements

- [Vanishing on a repeated argument](vanishing-on-a-repeated-argument.md) (`AlternatingMap`)
- [Swapping two inputs of an alternating map](swapping-two-inputs-of-an-alternating-map.md)

## In Mathlib

- [`AlternatingMap.curryLeft`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Alternating/Curry.lean#L37 "AlternatingMap.curryLeft"): holding the first argument apart from the remaining alternating arguments.
- [`AlternatingMap.alternatizeUncurryFin`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Alternating/Uncurry/Fin.lean#L104 "AlternatingMap.alternatizeUncurryFin"): antisymmetrizing an uncurried map with finite arity.
