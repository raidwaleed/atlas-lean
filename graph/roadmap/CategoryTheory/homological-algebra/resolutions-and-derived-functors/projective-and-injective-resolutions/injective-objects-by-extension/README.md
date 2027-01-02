# Injective objects by extension

An object $I$ in a category is injective if for every monomorphism $m:A\to B$ and every arrow $a:A\to I$, there exists $b:B\to I$ with $b\circ m=a$.

## Idea

Think of a map defined only on a subobject. Injectivity asks for an extension but does not make the extension unique.

## Statements

- [Injective objects by extension](statement.md) (`CategoryTheory.Injective`)

## In Mathlib

- Recognizing injectives in an abelian category by finite-colimit preservation of additive Yoneda: [`CategoryTheory.injective_of_preservesFiniteColimits_preadditiveYonedaObj`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/Injective/Basic.lean#L47 "CategoryTheory.injective_of_preservesFiniteColimits_preadditiveYonedaObj").
- In a preadditive category, an object is injective iff its additive Yoneda functor preserves epimorphisms: [`CategoryTheory.Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/Yoneda/Injective.lean#L39 "CategoryTheory.Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj").
