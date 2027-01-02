# Field axioms in a specified characteristic

For a natural number $p$, start with the first-order field axioms in the ring language. For $p=0$ adjoin, for every prime $q$, the sentence that the numeral $q$ is not zero. For prime $p$ adjoin the sentence that the numeral $p$ equals zero. For a nonzero nonprime $p$ adjoin falsity.

## Idea

The field with two elements satisfies the sentence saying $1+1=0$. It therefore fails the characteristic-zero theory at the prime two, without needing to test any of the other prime sentences.

## Statements

- [Selecting characteristic by ring sentences (`FirstOrder.Language.Theory.fieldOfChar`)](selecting-characteristic-by-ring-sentences.md).

## In Mathlib

- [The base field theory, formed from the ring-language sentences for the field axioms](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/ModelTheory/Algebra/Field/Basic.lean#L83 "FirstOrder.Language.Theory.field").
- [A field with the compatible ring-language structure models these axioms exactly when it has characteristic p](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/ModelTheory/Algebra/Field/CharP.lean#L70 "FirstOrder.Field.charP_iff_model_fieldOfChar").
