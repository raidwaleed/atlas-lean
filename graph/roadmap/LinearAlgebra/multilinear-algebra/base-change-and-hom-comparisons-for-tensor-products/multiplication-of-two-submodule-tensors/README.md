# Multiplication of two submodule tensors

For submodules $U,V$ of an algebra over a commutative semiring, the linear multiplication map on $U\otimes V$ sends a pure tensor $u\otimes v$ to the product $uv$ in the algebra, in that order.

## Idea

Even if neither submodule is closed under multiplication, the product still makes sense in the ambient algebra. This is why the target need not be either source submodule.

## Statements

- [Multiplying pure tensors in an ambient algebra](multiplying-pure-tensors-in-an-ambient-algebra.md) (`Submodule.mulMap_tmul`)

## In Mathlib

- [`Subalgebra.mulMap`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/TensorProduct/Subalgebra.lean#L212 "Subalgebra.mulMap"): multiplying tensors arising from subalgebras.
- [`Submodule.tensorToSpan_apply_tmul`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Span/TensorProduct.lean#L53 "Submodule.tensorToSpan_apply_tmul"): sending a scalar tensor a vector to its multiple in an extended span.
