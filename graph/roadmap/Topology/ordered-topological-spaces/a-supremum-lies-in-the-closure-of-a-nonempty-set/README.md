# A supremum lies in the closure of a nonempty set

In a linear order with its order topology, if $a$ is the least upper bound of a nonempty subset $S$, then $a$ is in the closure of $S$.

## Idea

The least upper bound need not itself be a member. Nevertheless no neighbourhood of it can miss every member. Reversing the order gives the corresponding statement for greatest lower bounds.

## Statements

- [A least upper bound belongs to the closure (`IsLUB.mem_closure`)](a-least-upper-bound-belongs-to-the-closure.md)

## In Mathlib

- [A greatest lower bound of a nonempty subset lies in its closure](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Order/IsLUB.lean#L50 "IsGLB.mem_closure")
