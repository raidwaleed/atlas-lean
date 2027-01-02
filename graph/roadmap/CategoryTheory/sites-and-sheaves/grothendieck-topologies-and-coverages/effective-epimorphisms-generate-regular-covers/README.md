# Effective epimorphisms generate regular covers

Let $C$ be preregular: given an effective epimorphism $Z\to Y$ and an arrow $X\to Y$, some effective epimorphism onto $X$ makes the composite factor through $Z$. An epimorphism is effective here if maps from its source agreeing on all pairs identified by it descend uniquely to its target. A sieve on $X$ covers in the regular topology exactly when it contains an effective epimorphism onto $X$.

## Idea

One arrow suffices as a witness. In sets a surjection does the job: all elements are accounted for, and its fibers specify the identifications.

## Statements

- [Effective epimorphisms generate regular covers](statement.md) — `CategoryTheory.regularTopology.mem_sieves_iff_hasEffectiveEpi`.

## In Mathlib

- [The equalizer condition on an effective epimorphism — `CategoryTheory.regularTopology.EqualizerCondition`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Coherent/RegularSheaves.lean#L66 "CategoryTheory.regularTopology.EqualizerCondition")
- [Detecting preregularity by a functor — `CategoryTheory.Functor.reflects_preregular`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Coherent/ReflectsPreregular.lean#L33 "CategoryTheory.Functor.reflects_preregular")
