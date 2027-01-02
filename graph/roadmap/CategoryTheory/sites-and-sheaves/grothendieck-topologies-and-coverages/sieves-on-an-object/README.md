# Sieves on an object

A sieve on X in a category C selects arrows into X, with the following closure rule: if f:Y → X is selected, then f ∘ g is selected for every g:Z → Y.

## Idea

For the category of open subsets of a space, this says that once an open subset is selected, so are all smaller opens.

## Statements

- [Sieves on an object](statement.md) — `CategoryTheory.Sieve`.

## In Mathlib

- [A presieve before closing under precomposition — `CategoryTheory.Presieve`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Sieves/Presieve.lean#L47 "CategoryTheory.Presieve")
- [Pulling a sieve back along a functor — `CategoryTheory.Presieve.functorPullback`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Sieves/Functoriality.lean#L46 "CategoryTheory.Presieve.functorPullback")
- [Viewing the arrows of a sieve as a presheaf — `CategoryTheory.Sieve.functor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Sieves/Presheaf.lean#L47 "CategoryTheory.Sieve.functor")
- [Shrinking a sieve presheaf to smaller types — `CategoryTheory.Sieve.shrinkFunctor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Sieves/Shrink.lean#L47 "CategoryTheory.Sieve.shrinkFunctor")
- [The sieve on which a section belongs to a chosen subfunctor — `CategoryTheory.Subfunctor.sieveOfSection`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Subfunctor/Sieves.lean#L34 "CategoryTheory.Subfunctor.sieveOfSection")
