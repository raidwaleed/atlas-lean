# Substitution in a bifunctor

Given bifunctors $F:C_1\times C_2\to B$ and $G:B\times C_3\to D$ in curried form, substitution in the first argument of $G$ gives the trifunctor with value $G(F(x_1,x_2),x_3)$. It acts in the first two variables through $F$ and then $G$, and in the third directly through $G$.

## Idea

The two inner variables jointly supply one input to the outer functor. The order of the variables determines which input is replaced.

## Statements

- [Substitution in a bifunctor: definition](statement.md) (`CategoryTheory.bifunctorComp₁₂`)

## In Mathlib

- [Substitute a functor of three variables into the second argument of a bifunctor](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/Quadrifunctor.lean#L40 "CategoryTheory.trifunctorComp₂₃₄")
