# Semisimple endomorphisms

For an endomorphism $f$ of a module over a commutative ring $R$, semisimplicity means that the same additive group, made into an $R[X]$-module by letting $X$ act as $f$, is a semisimple module.

## Idea

An $R[X]$-submodule is an $f$-invariant submodule. A direct-sum decomposition in that category therefore respects the operator rather than merely the underlying module.

## Statements

- [Semisimplicity of the polynomial-module action](semisimplicity-of-the-polynomial-module-action.md) (`Module.End.IsSemisimple`)

## In Mathlib

- [`Module.End.IsFinitelySemisimple.genEigenspace_eq_eigenspace`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Eigenspace/Semisimple.lean#L65 "Module.End.IsFinitelySemisimple.genEigenspace_eq_eigenspace"): collapse of generalized eigenspaces under finite semisimplicity.
