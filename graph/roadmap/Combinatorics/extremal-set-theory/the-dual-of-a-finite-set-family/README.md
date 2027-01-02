# The dual of a finite set family

Let $X$ be a finite set and $\mathcal A$ a finite family of finite sets on the same type, with decidable equality of elements. The dual family relative to $X$ consists of the subfamilies $\{A\in\mathcal A:x\in A\}$ as $x$ ranges over $X$. Equal subfamilies are included only once.

## Idea

Write the membership relation in a table with one row per set and one column per point. The new family reads the columns as subsets of the row labels.

## Statements

- [The dual of a finite set family](the-dual-of-a-finite-set-family.md) (`Finset.dualFamily`)

## In Mathlib

- [`Finset.vcDim_dualFamily_le`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/SetFamily/DualVC.lean#L162 "Finset.vcDim_dualFamily_le") — A bound on the VC dimension after exchanging the roles of sets and points.
