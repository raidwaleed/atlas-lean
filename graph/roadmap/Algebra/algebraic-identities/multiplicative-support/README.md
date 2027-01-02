# Multiplicative support

For a function f taking values in a type with a distinguished element 1, its multiplicative support is the set of inputs x for which f(x) differs from 1.

## Idea

The definition itself needs no multiplication. When the values lie in a monoid, factors indexed outside the multiplicative support can be omitted from a finite product because they are all the identity.

## Statements

- [Multiplicative support](statement.md) — `Function.mulSupport`.

## In Mathlib

- [The support of a product lies in the union of the factor supports — `Function.mulSupport_mul`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Group/Support.lean#L32 "Function.mulSupport_mul")
- [Finiteness of support along a fiber — `Function.mulSupport_along_fiber_finite_of_finite`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Notation/FiniteSupport.lean#L25 "Function.mulSupport_along_fiber_finite_of_finite")
- [Support bounds for pointwise lattice joins — `Function.mulSupport_sup`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/Group/Indicator.lean#L37 "Function.mulSupport_sup")
