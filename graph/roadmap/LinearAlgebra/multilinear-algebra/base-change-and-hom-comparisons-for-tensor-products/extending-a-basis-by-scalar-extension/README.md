# Extending a basis by scalar extension

Let $R$ be a commutative semiring, $A$ an $R$-algebra and $(b_i)$ an $R$-basis of $M$. The scalar extension $A\otimes_R M$ has an $A$-basis on the same indices, consisting of the vectors $1\otimes b_i$.

## Idea

Only the allowed coefficients change. The index of a coordinate does not need to record a choice of basis for the larger scalar algebra itself.

## Statements

- [Coordinates after extending the scalar algebra](coordinates-after-extending-the-scalar-algebra.md) (`Algebra.TensorProduct.basis`)

## In Mathlib

- [`IsBaseChange.basis`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/TensorProduct/IsBaseChangeFree.lean#L34 "IsBaseChange.basis"): transporting a basis along a specified base-change map.
