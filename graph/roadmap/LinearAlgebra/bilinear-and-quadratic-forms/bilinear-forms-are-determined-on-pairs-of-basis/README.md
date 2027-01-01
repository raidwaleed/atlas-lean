# Bilinear forms are determined on pairs of basis vectors

For a basis of a module over a commutative semiring, two bilinear forms on the module are equal if they have the same value on every ordered pair of basis vectors.

## Idea

Expand the first argument and then the second in the basis. Bilinearity expresses every value using only the pairwise basis evaluations.

## Statements

- [An equality test on a basis](an-equality-test-on-a-basis.md)
- [Alternating bilinear forms](alternating-bilinear-forms.md)
- [Nondegenerate bilinear forms](nondegenerate-bilinear-forms.md)

## In Mathlib

- [`LinearMap.BilinForm.restrict`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/BilinearForm/Basic.lean#L151 "LinearMap.BilinForm.restrict"): restricting a bilinear form to a submodule.
- [`LinearMap.BilinForm.IsRefl`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/BilinearForm/Properties.lean#L61 "LinearMap.BilinForm.IsRefl"): reflexivity of the zero-pairing relation for a bilinear form.
