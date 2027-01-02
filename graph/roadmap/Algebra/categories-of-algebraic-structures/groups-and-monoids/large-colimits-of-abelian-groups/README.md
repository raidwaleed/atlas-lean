# Large colimits of abelian groups

For a diagram of abelian groups with carriers in a universe $w$, indexed by a category with decidable equality of objects, the colimit exists in abelian groups with carriers in $w$ if and only if its formal quotient of sums of labelled elements by additivity and the diagram relations is small in $w$. The indexing objects and arrows may lie in other universes.

## Idea

The construction can start in a larger universe. It is the size of the quotient after imposing the relations, not the raw number of formal generators, that determines whether it fits.

## Statements

- [Large colimits of abelian groups — statement](statement.md) (`AddCommGrpCat.hasColimit_iff_small_quot`)

## In Mathlib

- [Verify the universal property of the generators-and-relations cocone](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Category/Grp/Colimits.lean#L255 "AddCommGrpCat.Colimits.colimitCoconeIsColimit")
