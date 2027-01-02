# Functions of several variables

For a natural number $n$, an ordered family of $n$ input types and a result type in the same universe, the curried function type is defined recursively. With no inputs it is the result type. Otherwise it is the function type from the first input type to the curried type for the remaining inputs.

## Idea

Application consumes one argument at a time; the residual value can itself still be a function. [Finitary operations](../finitary-operation.md) specialise this construction to one common type for the inputs and output.

## Statements

- [Definition of functions of several variables (`Function.FromTypes`)](definition-of-functions-of-several-variables.md).

## In Mathlib

- [The successor-arity rule when every argument has the same type](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Logic/Function/OfArity.lean#L42 "Function.ofArity_succ").
