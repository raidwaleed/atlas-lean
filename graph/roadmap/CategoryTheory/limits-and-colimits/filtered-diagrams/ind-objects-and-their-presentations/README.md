# Ind-objects and their presentations

Let $C$ have morphisms in universe $v$, and let $A$ be a presheaf of $v$-small types on $C$. A presentation of $A$ as an ind-object consists of a $v$-small filtered category $I$, a functor $F:I\to C$, and compatible maps $\operatorname{Hom}_C(-,F(i))\to A$ exhibiting $A$ as the colimit of these representables.

## Idea

A representable presheaf already has a presentation: take a single stage, the object it represents. Allowing many filtered stages lets maps into different representables be compared after passing further along the diagram.

## Statements

- [An ind-object presentation](an-ind-object-presentation.md) — `CategoryTheory.Limits.IndObjectPresentation`.
- [Existence of an ind-object presentation](existence-of-an-ind-object-presentation.md) — `CategoryTheory.Limits.IsIndObject`. This forgets the chosen presentation and records only its existence, giving the property used to recognise an ind-object.

## In Mathlib

- [Maps out of a colimit of representables — `CategoryTheory.colimitYonedaHomEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Indization/LocallySmall.lean#L46 "CategoryTheory.colimitYonedaHomEquiv")
- [Presentations of parallel maps — `CategoryTheory.IndParallelPairPresentation`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Indization/ParallelPair.lean#L37 "CategoryTheory.IndParallelPairPresentation")
- [Representables distinguish morphisms of ind-objects — `CategoryTheory.Ind.isSeparating_range_yoneda`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Generator/Indization.lean#L33 "CategoryTheory.Ind.isSeparating_range_yoneda")
