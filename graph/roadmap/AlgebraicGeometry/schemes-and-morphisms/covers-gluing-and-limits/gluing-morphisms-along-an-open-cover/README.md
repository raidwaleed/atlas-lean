# Gluing morphisms along an open cover

Let $(U_i→X)_{i∈I}$ be an open cover of a scheme $X$, let $Y$ be a scheme, and choose a morphism $f_i:U_i→Y$ for every index $i$. Suppose that for every pair $i,j$ the two maps to $Y$ obtained by projection from the overlap $U_i×_X U_j$ agree. Gluing these maps gives a morphism $X→Y$.

## Idea

The overlap condition means there is no choice of which local description to use at a point lying in two charts.

## Statements

- [Gluing morphisms along an open cover](statement.md) — `AlgebraicGeometry.Scheme.Cover.glueMorphisms`.

## In Mathlib

- [The Zariski hypercover formed by the gluing charts and their pairwise overlaps](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/GluingOneHypercover.lean#L42 "AlgebraicGeometry.Scheme.GlueData.oneHypercover")
- [Assembling the local schemes in a relative gluing datum](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/RelativeGluing.lean#L106 "AlgebraicGeometry.Scheme.Cover.RelativeGluingData.glued")
