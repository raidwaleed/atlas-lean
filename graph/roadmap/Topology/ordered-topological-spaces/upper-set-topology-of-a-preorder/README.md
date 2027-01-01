# Upper-set topology of a preorder

On a preorder $X$ the upper-set topology declares $U\subseteq X$ open exactly when $x\in U$ and $x\le y$ imply $y\in U$.

## Idea

The principal upper set of a point is its smallest open neighbourhood. Reversing the order gives the lower-set topology, whose opens are downward closed instead.

## Statements

- [The upper-set topology of a preorder (`Topology.upperSet`)](the-upper-set-topology-of-a-preorder.md)

## In Mathlib

- [Downward-closed subsets are the opens for the dual construction](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Order/UpperLowerSetTopology.lean#L82 "Topology.lowerSet")
- [The upper-set topology of a linear order is completely normal](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Separation/LinearUpperLowerSetTopology.lean#L22 "instCompletelyNormalSpaceOfIsUpperSet")
