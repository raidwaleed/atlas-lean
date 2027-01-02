# Maps of first-order languages

A map of languages assigns to every function symbol a function symbol of the same arity in the target language and to every relation symbol a relation symbol of the same arity in the target.

## Idea

One can read a target-language structure in the source language by interpreting each symbol through its assigned target symbol.

## Statements

- [An arity-preserving translation of symbols (`FirstOrder.Language.LHom`)](an-arity-preserving-translation-of-symbols.md).

## In Mathlib

- [Pulling an interpretation back along the map of languages](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/ModelTheory/LanguageMap.lean#L73 "FirstOrder.Language.LHom.reduct").
