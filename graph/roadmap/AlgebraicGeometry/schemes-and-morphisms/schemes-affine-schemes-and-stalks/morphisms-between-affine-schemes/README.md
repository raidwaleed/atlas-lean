# Morphisms between affine schemes

For commutative rings $R$ and $S$, maps of schemes from $\operatorname{Spec} S$ to $\operatorname{Spec} R$ correspond bijectively to unital ring homomorphisms from $R$ to $S$. The inverse sends a ring map to the induced map of spectra.

## Idea

Pulling back a function reverses the direction of the arrow. On affine schemes the ring of global functions already contains enough information to recover the whole map.

## Statements

- [Morphisms between affine schemes](statement.md) — `AlgebraicGeometry.Spec.homEquiv`.
- [Global sections of the spectrum of a ring](global-sections-of-the-spectrum-of-a-ring.md) — `AlgebraicGeometry.StructureSheaf.globalSectionsIso`.

## In Mathlib

- [Identifying an affine scheme with the spectrum of its global functions](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/AffineScheme.lean#L68 "AlgebraicGeometry.Scheme.isoSpec")
- [The spectrum functor equips the prime spectrum with its locally ringed space structure](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/Spec.lean#L266 "AlgebraicGeometry.Spec.toLocallyRingedSpace")
