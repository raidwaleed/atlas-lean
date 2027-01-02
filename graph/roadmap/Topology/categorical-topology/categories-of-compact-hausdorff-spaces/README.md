# Categories of compact Hausdorff spaces

For a property $P$ of topological spaces, an object of the category of compact Hausdorff spaces with property $P$ is a topological space that is compact, Hausdorff and satisfies $P$; morphisms are continuous maps. Taking $P$ always true gives the category of compact Hausdorff spaces.

## Idea

One definition serves compact Hausdorff, profinite, light profinite and Stonean spaces at once, so a construction such as a binary product or a finite coproduct is made once, for every property $P$ that the construction preserves.

## Statements

- [Compact Hausdorff spaces with a property (`CompHausLike`)](compact-hausdorff-spaces-with-a-property.md)
- [The category of compact Hausdorff spaces (`CompHaus`)](the-category-of-compact-hausdorff-spaces.md): Specializes the main definition to the property that always holds.

## In Mathlib

- [When the product of two objects again has the property, the product space with its projections is their product in the category](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/CompHausLike/Cartesian.lean#L51 "CompHausLike.productIsLimit")
- [When the disjoint union of finitely many objects again has the property, it is their coproduct in the category](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/CompHausLike/Limits.lean#L104 "CompHausLike.finiteCoproduct.isColimit")
- [The terminal compact Hausdorff space is the one-point space](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/CompHaus/Limits.lean#L41 "CompHaus.terminalIsoPUnit")
- [A presheaf preserving finite products sends a finite disjoint union to the product of its values](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/CompHausLike/SigmaComparison.lean#L70 "CompHausLike.isIsoSigmaComparison")
- [Compacta: sets with a limit for every ultrafilter, the algebras for the ultrafilter monad](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/Compactum.lean#L86 "Compactum")
