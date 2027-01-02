# Finite fibers of a quasi-compact locally quasi-finite morphism

Let $f:X→Y$ be a quasi-compact, locally quasi-finite scheme map. Quasi-compact means inverse images of quasi-compact opens are quasi-compact; locally quasi-finite refers to the induced ring maps on affine charts having finite-dimensional fibre algebras over the residue fields. Then for every point $y$ of $Y$ the set of points of $X$ mapping to $y$ is finite.

## Idea

Local quasi-finiteness constrains fibers locally. Quasi-compactness lets finitely many such neighborhoods control the whole fiber.

## Statements

- [Finiteness of each point fiber](finiteness-of-each-point-fiber.md) — `AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton`.

## In Mathlib

- [The inverse-image condition defining quasi-compactness](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/Morphisms/QuasiCompact.lean#L42 "AlgebraicGeometry.QuasiCompact")
