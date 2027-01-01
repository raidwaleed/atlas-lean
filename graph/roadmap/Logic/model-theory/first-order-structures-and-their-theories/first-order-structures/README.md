# First-order structures

An interpretation of a language on a type $M$ assigns to each function symbol of arity $n$ a function from $n$-tuples in $M$ to $M$, and to each relation symbol of arity $n$ a predicate on such tuples. This includes arity zero.

## Idea

A language specifies which symbols may occur, not what they mean. Interpreting a nullary function symbol, for example, selects an element of the carrier.

## Statements

- [Interpreting a first-order language (`FirstOrder.Language.Structure`)](interpreting-a-first-order-language.md).

## In Mathlib

- [Bundling a nonempty carrier, its interpretation and satisfaction of a theory](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/ModelTheory/Bundled.lean#L75 "FirstOrder.Language.Theory.ModelType").
