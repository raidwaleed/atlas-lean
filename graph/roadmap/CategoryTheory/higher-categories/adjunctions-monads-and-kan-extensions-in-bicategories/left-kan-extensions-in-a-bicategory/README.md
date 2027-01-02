# Left Kan extensions in a bicategory

Let $f:a\to b$ and $g:a\to c$ be 1-cells. A left extension consists of $h:b\to c$ and a 2-cell $u:g\Rightarrow hf$. It is a left Kan extension if for each other extension $(k,v)$ there is a unique 2-cell $h\Rightarrow k$ whose whiskering by $f$, composed after $u$, equals $v$.

## Idea

Many extensions may fill the triangle. The Kan condition distinguishes an initial one by comparison maps out of it.

## Statements

- [Left Kan extensions in a bicategory: definition](statement.md) (`CategoryTheory.Bicategory.LeftExtension.IsKan`)

## In Mathlib

- [Kan extensions and Kan lifts in bicategories (`LeftExtension`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Bicategory/Extension.lean#L57 "CategoryTheory.Bicategory.LeftExtension")
