# Special linear groups

Let $R$ be a commutative ring and $V$ an $R$-module. The special linear group of $V$ consists of the invertible $R$-linear maps $u:V\to V$ whose determinant is one, with composition as the operation. The determinant used here is defined to be one if $V$ has no finite basis, so in that case the group includes every linear automorphism. For $V=R^I$ with a finite index set $I$, [the coordinate isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SpecialLinearGroup.lean#L299 "Matrix.SpecialLinearGroup.toLin'_equiv") identifies it with [the group of $I$-by-$I$ matrices of determinant one](../../../../Geometry/geometric-group-theory/ping-pong-and-free-subgroups/special-linear-group.md). There the operation is matrix multiplication, the identity is the identity matrix, and the inverse is the adjugate.

## Idea

The determinant is a homomorphism on the invertible matrices. Asking for determinant one picks out its kernel, which explains why conjugating a special linear matrix by any invertible matrix leaves it in the special linear group.

Source: Mathlib, [the determinant-one subgroup is the determinant kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean#L425 "Matrix.SpecialLinearGroup.range_toGL_eq_ker_det").

## Statements

- [Determinant-one linear automorphisms of a module](determinant-one-automorphisms.md) — the definition for a module $V$; for $V=R^I$ it recovers the matrix group.

## In Mathlib

- [Multiplication of determinant-one matrices](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L120 "Matrix.SpecialLinearGroup.hasMul")
- [The identity matrix](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L123 "Matrix.SpecialLinearGroup.hasOne")
- [Inversion by the adjugate](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L117 "Matrix.SpecialLinearGroup.hasInv")
