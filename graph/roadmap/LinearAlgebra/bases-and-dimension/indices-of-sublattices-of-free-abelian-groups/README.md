# Indices of sublattices of free abelian groups

Let an abelian group and an additive subgroup each have an integer basis indexed by the same finite set with decidable equality. The subgroup index is the absolute value of the determinant of the subgroup basis vectors expressed in the ambient basis.

## Idea

Changing the orientation of either basis can reverse a determinant's sign. Its absolute value retains the number of cosets without retaining that choice.

## Statements

- [The determinant formula for subgroup index](the-determinant-formula-for-subgroup-index.md) (`AddSubgroup.index_eq_natAbs_det`)

## In Mathlib

- [`Module.Basis.SmithNormalForm.toAddSubgroup_index_eq_ite`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/FreeModule/Int.lean#L152 "Module.Basis.SmithNormalForm.toAddSubgroup_index_eq_ite"): reading an index from Smith normal form, including deficient rank.
- [`ModN.natCard_eq`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/FreeModule/ModN.lean#L115 "ModN.natCard_eq"): counting the residue classes modulo a positive integer in a finite free abelian group.
