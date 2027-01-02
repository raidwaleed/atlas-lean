# Mates under adjunctions

Let L₁:C → D and L₂:E → B have right adjoints R₁ and R₂ respectively. For G:C → E and H:D → B, natural transformations L₂ ∘ G ⇒ H ∘ L₁ are in bijection with natural transformations G ∘ R₁ ⇒ R₂ ∘ H.

## Idea

The correspondence changes which side of a square carries the adjoints. A mate is always defined, but moving around the square need not preserve invertibility of its two-cell.

## Statements

- [Mates under adjunctions](statement.md) — `CategoryTheory.mateEquiv`.

## In Mathlib

- [The comparison for a composite of left adjoints — `CategoryTheory.Adjunction.leftAdjointCompIso`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L74 "CategoryTheory.Adjunction.leftAdjointCompIso")
