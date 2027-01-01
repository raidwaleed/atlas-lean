# Transport of arrows along isomorphisms

In a category $C$, let $a:X\cong X'$ and $b:Y\cong Y'$ be isomorphisms, where the primed letters denote the new endpoints. Transport sends each $f:X\to Y$ to $b\circ f\circ a^{-1}:X'\to Y'$. This is a bijection; it sends an arrow back by composing with $a$ at the source and $b^{-1}$ at the target.

## Idea

The inverse is used at the source and the forward map at the target. When source and target agree this becomes conjugation on endomorphisms.

## Statements

- [Transport of arrows along isomorphisms: definition](statement.md) (`CategoryTheory.Iso.homCongr`)

## In Mathlib

- [Conjugate an endomorphism using an isomorphism of its underlying objects](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Conj.lean#L43 "CategoryTheory.Iso.conj")
