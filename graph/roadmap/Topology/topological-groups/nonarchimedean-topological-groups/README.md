# Nonarchimedean topological groups

A group $G$ with a topology is nonarchimedean when multiplication and inversion are continuous and every neighbourhood of $1$ contains an open subgroup of $G$.

## Idea

A small subgroup stays small under arbitrarily many products of its own elements. Its cosets give neighbourhoods of the same shape at every point of the group.

## Statements

- [Open subgroups as a neighbourhood basis (`NonarchimedeanGroup`)](open-subgroups-as-a-neighbourhood-basis.md)

## In Mathlib

- [The uniform completion of a nonarchimedean uniform additive group is nonarchimedean](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Nonarchimedean/Completion.lean#L29 "instNonarchimedeanAddGroupCompletion")
- [In a Hausdorff nonarchimedean group distinct points lie in disjoint cosets of some open subgroup](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Nonarchimedean/TotallyDisconnected.lean#L44 "NonarchimedeanGroup.exists_openSubgroup_separating")
