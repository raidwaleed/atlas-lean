# Tensor products distribute over direct sums

Let $R$ be a commutative semiring and $S$ an $R$-algebra. Let $(M_i)$ be $S$-modules with compatible $R$-action and $(N_j)$ be $R$-modules, with decidable equality of the two index types. Tensoring their direct sums over $R$ gives an $S$-module linearly equivalent to the direct sum of $M_i\otimes_R N_j$ over all pairs $(i,j)$.

## Idea

A vector in a direct sum has only finitely many nonzero components. Expanding two such vectors bilinearly therefore produces a finite table of component tensors.

## Statements

- [A summand for every pair of indices](a-summand-for-every-pair-of-indices.md) (`TensorProduct.directSum`)

## In Mathlib

- [`TensorProduct.finsuppLeft`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/DirectSum/Finsupp.lean#L54 "TensorProduct.finsuppLeft"): extracting finitely supported coordinates from the left factor.
- [`DirectSum.tensorDecomposition`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/TensorProduct/Decomposition.lean#L125 "DirectSum.tensorDecomposition"): transporting an internal direct-sum decomposition through tensoring.
- [`TensorProduct.piRight`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L92 "TensorProduct.piRight"): distributing over a finite product in the right factor.
- [`TensorProduct.prodRight`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/TensorProduct/Prod.lean#L42 "TensorProduct.prodRight"): the binary product comparison on the right.
