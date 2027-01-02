# Profinite groups and their finite quotients

A profinite group is a compact Hausdorff totally disconnected space equipped with a group law for which multiplication and inversion are continuous.

## Idea

An open normal subgroup gives a discrete quotient, which is finite by compactness. Taking all these quotients retains enough information to recover the original topological group.

## Statements

- [Profinite groups (`ProfiniteGrp`)](profinite-groups.md)
- [Closed subgroups as profinite groups](closed-subgroups-as-profinite-groups.md): the group structure and topology on a closed subgroup.

## In Mathlib

- [A profinite group is topologically isomorphic to the inverse limit of its quotients by open normal subgroups](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Limits.lean#L144 "ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor")
