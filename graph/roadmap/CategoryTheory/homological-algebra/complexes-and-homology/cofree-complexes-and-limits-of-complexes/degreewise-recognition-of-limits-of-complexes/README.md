# Degreewise recognition of limits of complexes

Let $C$ be a category with zero morphisms. A cone on a diagram of complexes of one fixed shape is limiting if its evaluation in each degree is a limit cone in $C$. The mediating chain map has as its components the mediating maps of those degreewise limits.

## Idea

Uniqueness at each target degree forces the two candidate composites with its differential to agree. No independent choice of a differential on the cone vertex is needed.

## Statements

- [Degreewise recognition of limits of complexes — definition](statement.md) (`HomologicalComplex.isLimitOfEval`)

## In Mathlib

- [Identify the degree object of a binary biproduct (`HomologicalComplex.biprodXIso`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/HomologicalComplexBiprod.lean#L49 "HomologicalComplex.biprodXIso")
- [Construct a kernel when the component maps have kernels (`HomologicalComplex.hasKernel_of_hasKernel_f`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/HomologicalComplexKernels.lean#L26 "HomologicalComplex.hasKernel_of_hasKernel_f")
