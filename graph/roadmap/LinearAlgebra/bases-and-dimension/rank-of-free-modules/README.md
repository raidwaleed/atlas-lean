# Rank of free modules

Let $M$ be a module over a semiring $R$ satisfying the strong rank condition: an injective linear map $R^n\to R^m$ between finite free modules forces $n\le m$. For every basis of $M$ indexed by a set $I$, the cardinality of $I$ equals the cardinal rank of $M$.

## Idea

A basis is linearly independent, so its size is a lower bound for rank. It also spans the module, so no independent family can be larger. The two bounds agree, regardless of which basis is used.

## Statements

- [The cardinality of an arbitrary basis](counting-the-indices-in-a-chosen-free-basis.md) (`Module.Basis.mk_eq_rank''`)

## In Mathlib

- [`rank_eq_one_iff`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Dimension/FreeAndStrongRankCondition.lean#L105 "rank_eq_one_iff"): characterizing a free module of rank one by a single nonzero generator.
- [`rank_eq_card_basis`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean#L337 "rank_eq_card_basis"): the rank equals the size of a finite basis.
- [`Module.Free.rank_eq_card_chooseBasisIndex`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Dimension/Free.lean#L161 "Module.Free.rank_eq_card_chooseBasisIndex"): applying the basis formula to the chosen basis of a free module.
