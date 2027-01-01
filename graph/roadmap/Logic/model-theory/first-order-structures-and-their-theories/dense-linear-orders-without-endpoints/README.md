# Dense linear orders without endpoints

In a language equipped with a distinguished binary order relation, the theory of dense linear orders without endpoints consists of the linear-order axioms for that relation together with three sentences: there is no greatest element, there is no least element, and between any two strictly ordered elements there is another.

## Idea

Density controls what happens between comparable elements; it does not rule out either endpoint. The theory imposes both endpoint conditions separately.

## Statements

- [The density and endpoint axioms (`FirstOrder.Language.dlo`)](the-density-and-endpoint-axioms.md).

## In Mathlib

- [Any two countably infinite models in the pure order language are isomorphic](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/ModelTheory/Order.lean#L542 "FirstOrder.Language.aleph0_categorical_dlo").
- [The theory in the pure order language is complete](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/ModelTheory/Order.lean#L550 "FirstOrder.Language.dlo_isComplete").
