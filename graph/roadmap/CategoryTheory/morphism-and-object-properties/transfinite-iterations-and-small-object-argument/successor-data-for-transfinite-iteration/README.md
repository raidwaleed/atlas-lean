# Successor data for transfinite iteration

In a category $C$, successor data consist of a chosen starting object $X_0$, an assignment of an object $s(X)$ to each object $X$ of $C$, and an arrow $X\to s(X)$ for each $X$. There is no requirement that $X_0$ be an initial object or that $s$ act on arrows.

## Idea

Even without maps between arbitrary successors, the specified arrows tell an iteration how to advance along a single chain. Limit stages require colimits instead.

## Statements

- [Successor data for transfinite iteration — definition](statement.md) (`CategoryTheory.SmallObject.SuccStruct`)

## In Mathlib

- [Assemble the stages into a functor on a well-order when the category admits the required iterations](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/SmallObject/TransfiniteIteration.lean#L42 "CategoryTheory.SmallObject.SuccStruct.iterationFunctor")
