# Products of localization functors

Let $J$ be a finite indexing type. For each $j$ in $J$, let $L_j:C_j\to D_j$ be a localization at a class $W_j$ containing all identities. Then the coordinatewise functor between the product categories localizes at the class of tuples $(f_j)$ with $f_j\in W_j$ for every $j$.

## Idea

In the product category inversion can be performed coordinate by coordinate; the identities let one coordinate change while the others stay fixed.

## Statements

- [Products of localization functors](statement.md) (`CategoryTheory.Functor.IsLocalization.pi`).

## In Mathlib

- [Binary products of localization functors (`prod`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/Prod.lean#L141 "CategoryTheory.Functor.IsLocalization.prod")
