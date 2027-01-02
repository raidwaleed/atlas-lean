# Functors reflecting isomorphisms

A functor $F:C\to D$ reflects isomorphisms if for every arrow $f$ of $C$, invertibility of $F(f)$ in $D$ implies invertibility of $f$ in $C$.

## Idea

Every functor sends an inverse to an inverse. Reflection is the converse test: it rules out a noninvertible arrow acquiring an inverse under the functor.

## Statements

- [Functors reflecting isomorphisms: definition](statement.md) (`CategoryTheory.Functor.ReflectsIsomorphisms`)

## In Mathlib

- [A functor reflecting isomorphisms and preserving monos and epis into a balanced category makes its source balanced](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/ReflectsIso/Balanced.lean#L39 "CategoryTheory.Functor.balanced_of_preserves")
