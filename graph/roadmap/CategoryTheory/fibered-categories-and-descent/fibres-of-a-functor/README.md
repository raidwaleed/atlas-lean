# Fibres of a functor

For a functor $p:E\to B$ and $S$ in $B$, the fibre category has objects $a$ of $E$ with $p(a)=S$. Its arrows are the arrows of $E$ projecting to the identity of $S$, with endpoints identified by these equalities. Identities and composites are inherited from $E$.

## Idea

For the projection from families of sets to their index sets, a map in the fibre over S is a map of families over S. It can change the elements in a fibre, but cannot send them to a different index.

## Statements

- [Fibres of a functor: definition](statement.md) (`CategoryTheory.Functor.Fiber.fiberCategory`)

## In Mathlib

- [Fibers of functors (`HasFibers`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/FiberedCategory/HasFibers.lean#L68 "HasFibers")
