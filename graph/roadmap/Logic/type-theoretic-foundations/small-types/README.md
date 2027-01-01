# Small types

A type $A$ in universe $v$ is small relative to universe $w$ if there exists a type $S$ in universe $w$ for which the type of equivalences from $A$ to $S$ is nonempty.

## Idea

A type presented in a large universe can still have just two elements. A bijection to the Booleans certifies its smallness without changing its original presentation.

## Statements

- [Smallness relative to a universe](smallness-relative-to-a-universe.md) (`Small`).

## In Mathlib

- [Comparing two universes by smallness of every type in the first](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Basic/UnivLE.lean#L52 "UnivLE").
- [The map into the universe lift is bijective](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ULift.lean#L102 "ULift.up_bijective").
- [The projection from a universe lift is injective](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Logic/Function/ULift.lean#L19 "ULift.down_injective").
- [Universe comparison via an embedding between the types of ordinals](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/SetTheory/Cardinal/UnivLE.lean#L34 "univLE_iff_exists_embedding").
