# Universal property of indexed tensor products

For a family of modules over a commutative semiring, multilinear maps from the family into a module $E$ form a module linearly equivalent to the linear maps from its indexed tensor product into $E$. The correspondence sends a pure tensor to the value of the original multilinear map on its factors.

## Idea

A pure tensor takes one entry from every factor. Requiring multilinearity before passing to the tensor product makes its value independent of the chosen expansion.

## Statements

- [Linearizing maps of a family of modules](linearizing-maps-of-a-family-of-modules.md) (`PiTensorProduct.lift`)

## In Mathlib

- [`Basis.piTensorProduct`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/PiTensorProduct/Basis.lean#L41 "Basis.piTensorProduct"): coordinates from bases in the individual factors.
- [`PiTensorProduct.finite`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/PiTensorProduct/Finite.lean#L29 "PiTensorProduct.finite"): finite generation for a finite family of finitely generated factors.
- [`PiTensorProduct.submodule_span_eq_top`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/PiTensorProduct/Generators.lean#L132 "PiTensorProduct.submodule_span_eq_top"): spanning the product by tensors of generators.
- [`MultilinearMap.domCoprodDep`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Multilinear/TensorProduct.lean#L42 "MultilinearMap.domCoprodDep"): combining multilinear maps on disjoint families of arguments using a tensor product.
