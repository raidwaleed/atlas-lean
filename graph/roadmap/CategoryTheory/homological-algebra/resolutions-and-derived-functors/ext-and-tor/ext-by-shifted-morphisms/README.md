# Ext by shifted morphisms

Fix a universe $w$ and an abelian category $C$ with Ext small in $w$. For $X,Y$ in $C$ and a natural number $n$, $\operatorname{Ext}^n_C(X,Y)$ is a type in $w$ representing the maps from $X[0]$ to $Y[0][n]$ in the localization of integer-indexed cochain complexes at quasi-isomorphisms. Here $X[0]$ and $Y[0]$ are concentrated in degree zero, $[n]$ is cochain shift, and quasi-isomorphisms are maps inducing isomorphisms on homology in every degree.

## Idea

The objects stay in one degree before localization. Inverting quasi-isomorphisms allows a resolution with more degrees to represent the source, making maps into a shifted target possible.

## Statements

- [Ext by shifted morphisms](statement.md) (`CategoryTheory.Abelian.Ext`)

## In Mathlib

- Local smallness and enough injectives give small Ext groups: [`CategoryTheory.hasExt_of_enoughInjectives`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughInjectives.lean#L127 "CategoryTheory.hasExt_of_enoughInjectives").
- Local smallness and enough projectives give the dual smallness criterion: [`CategoryTheory.hasExt_of_enoughProjectives`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughProjectives.lean#L138 "CategoryTheory.hasExt_of_enoughProjectives").
