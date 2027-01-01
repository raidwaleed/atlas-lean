# Internal monoid structures

A monoid structure on $X$ in a monoidal category with tensor unit $I$ is a unit $I\to X$ and a multiplication $X\otimes X\to X$. Multiplying after the unit on either side gives the corresponding unitor, and the two iterated products on three copies agree after applying the associator.

## Idea

In sets with cartesian product these arrows select an element and an ordinary binary operation. With tensor products of modules, the same arrows encode an algebra instead.

## Statements

- [Internal monoid structures](statement.md) (`CategoryTheory.MonObj`)

## In Mathlib

- Transferring monoids to the tensor-reversed category: [`MonObj.mopEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Opposite/Mon.lean#L100 "MonObj.mopEquiv").
