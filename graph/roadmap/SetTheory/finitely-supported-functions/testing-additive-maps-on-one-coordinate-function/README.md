# Testing additive maps on one-coordinate functions

Let $I$ be an index type and let $M,N$ be types with addition and a two-sided zero, and let $f,g$ be zero- and addition-preserving maps from the finitely supported $M$-valued functions on $I$ to $N$. If they agree on every function supported at a single prescribed index with any prescribed value there, then $f=g$.

## Idea

The input functions decompose into contributions from individual coordinates. Comparing these contributions suffices to compare the additive maps.

## Statements

- [Testing additive maps on one-coordinate functions (`Finsupp.addHom_ext`)](the-statement-in-detail.md).

## In Mathlib

- [Testing homomorphisms in the dependent case when equality of indices is decidable](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/DFinsupp/Ext.lean#L50 "DFinsupp.addHom_ext").
