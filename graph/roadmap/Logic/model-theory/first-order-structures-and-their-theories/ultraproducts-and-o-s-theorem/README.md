# Ultraproducts and Łoś's theorem

Let an ultrafilter on an index type and a family of nonempty structures for a single language be given. Łoś's theorem says that for any formula and any assignment of a family of elements, one from each structure, to each free variable, the formula holds on the corresponding classes in the ultraproduct if and only if the indices at which it holds under the component assignments form a member of the ultrafilter.

## Idea

Induct on the construction of the formula. For negation, the ultrafilter contains exactly one of a set of indices and its complement. If witnesses exist on an ultrafilter-large set of indices, choose one at each of those indices and fill the remaining coordinates arbitrarily. By induction, the resulting class witnesses the existential formula in the ultraproduct.

## Statements

- [Testing truth on an ultrafilter-large set (`FirstOrder.Language.Ultraproduct.realize_formula_cast`)](testing-truth-on-an-ultrafilter-large-set.md).

## In Mathlib

- [A sentence holds in the ultraproduct exactly when it holds on an ultrafilter-large set of indices](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/ModelTheory/Ultraproducts.lean#L157 "FirstOrder.Language.Ultraproduct.sentence_realize").
