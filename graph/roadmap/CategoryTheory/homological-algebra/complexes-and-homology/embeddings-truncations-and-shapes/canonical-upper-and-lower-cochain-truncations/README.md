# Canonical upper and lower cochain truncations

In a category with zero morphisms and a zero object, let $K$ be an integer-indexed cochain complex admitting homology in every degree. Its canonical truncation at or below an integer $n$ keeps $K^i$ below $n$, uses the kernel of the outgoing differential (the cycles) in degree $n$, and is zero above $n$. The incoming differential at $n$ factors through the cycles inclusion.

In the other direction, lower truncation uses a quotient at the boundary and has a canonical map out of the original complex.

## Idea

Replacing the boundary term by cycles, rather than by the entire term, keeps precisely the elements that satisfied the old outgoing equation.

## Statements

- [Canonical upper truncation of a cochain complex — definition](statement.md) (`CochainComplex.truncLE`)

- [Canonical lower truncation](lower-truncation.md) (`CochainComplex.truncGE`) — This is the dual boundary construction: it kills incoming boundaries rather than selecting outgoing cycles.

## In Mathlib

- [Construct upper truncations for general eligible shape embeddings (`HomologicalComplex.truncLE`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/Embedding/TruncLE.lean#L78 "HomologicalComplex.truncLE")
- [The inclusion preserves homology at retained degrees (`HomologicalComplex.quasiIsoAt_ιTruncLE`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/Embedding/TruncLEHomology.lean#L68 "HomologicalComplex.quasiIsoAt_ιTruncLE")
- [At the dual truncation boundary use the quotient by the incoming differential (`HomologicalComplex.truncGE'`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/Embedding/TruncGE.lean#L104 "HomologicalComplex.truncGE'")
- [The lower-truncation projection preserves homology on its retained degrees (`HomologicalComplex.quasiIsoAt_πTruncGE`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/Embedding/TruncGEHomology.lean#L166 "HomologicalComplex.quasiIsoAt_πTruncGE")
