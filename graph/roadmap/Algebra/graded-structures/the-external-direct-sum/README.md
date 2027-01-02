# The external direct sum

Let $I$ be an index type and let $M_i$ be an additive commutative monoid for each $i\in I$. Their external direct sum consists of families $(x_i)_{i\in I}$ with $x_i\in M_i$ and $x_i=0$ for all but finitely many $i$. Its zero family and addition are defined coordinatewise.

## Idea

Finite support is what makes it possible to sum the components into a single target.

## Statements

- [The external direct sum — definition](statement.md) (`DirectSum`)
- [Inclusion of a summand in an external direct sum](inclusion-of-a-summand.md) (`DirectSum.of`)
- [Evaluation of an induced additive map on a summand](induced-map-on-a-summand.md) (`DirectSum.toAddMonoid_of`)

## In Mathlib

- [For a constant family of semimodules, finite-support functions are linearly equivalent to the direct sum](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/DirectSum/Finsupp.lean#L38 "finsuppLEquivDirectSum")
- [Extend a family of linear maps from the summands to one target to a linear map on the direct sum](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/DirectSum/Module.lean#L109 "DirectSum.toModule")
