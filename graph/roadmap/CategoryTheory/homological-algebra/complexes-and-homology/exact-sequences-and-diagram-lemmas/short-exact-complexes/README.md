# Short exact complexes

In a category with zero morphisms, a short complex $A\xrightarrow{f}B\xrightarrow{g}C$ is short exact when it is exact at $B$, $f$ is monic and $g$ is epic.

## Idea

Exactness at the middle cannot by itself control either endpoint: adding a kernel to the first domain or a cokernel to the last target can leave the middle unchanged.

## Statements

- [Short exact complexes — definition](statement.md) (`CategoryTheory.ShortComplex.ShortExact`)

## In Mathlib

- [Reflect short exactness through a faithful functor under the preservation hypotheses (`CategoryTheory.ShortExact.shortExact_map_iff`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/ShortExact.lean#L38 "CategoryTheory.ShortExact.shortExact_map_iff")
- [Pull back a short complex along a map to its last object (`CategoryTheory.ShortComplex.pull`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/ShortComplex/Pullback.lean#L35 "CategoryTheory.ShortComplex.pull")
- [Push out a short complex along a map from its first object (`CategoryTheory.ShortComplex.push`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/ShortComplex/Pushout.lean#L35 "CategoryTheory.ShortComplex.push")
