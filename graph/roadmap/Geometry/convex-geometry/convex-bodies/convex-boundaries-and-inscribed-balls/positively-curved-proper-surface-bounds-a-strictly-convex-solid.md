# A positively curved properly embedded surface bounds a strictly convex solid

A convex surface in three-space is understood here as a boundary: it is the **solid**, not the surface, that contains chords. Write $K$ for the product of the principal curvatures. At a point where $K>0$, choose the unit normal $N$ so that $-dN$ is positive definite; in tangent coordinates the surface then bounds the epigraph of a locally strictly convex function. These local sides form the boundary of one convex solid:

**Theorem.** Let $\Sigma\subset\mathbb R^3$ be a nonempty connected smooth surface without boundary, properly embedded (the preimage of every compact set is compact), with $K>0$ at every point. Let $U$ be the component of $\mathbb R^3\setminus\Sigma$ into which the normal $N$ points. Then $R=U\cup\Sigma$ is a closed strictly convex set with interior $U$ and boundary $\Sigma$: for distinct $x,y\in R$, the open segment between them lies in $U$.

This conclusion holds for compact and noncompact proper surfaces, not for a disconnected union of positive-curvature components.

## Depends on

- [A connected properly embedded surface has two sides](two-sides-of-a-properly-embedded-surface.md)
- [Reading principal curvatures from second-order contact](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/quadratic-contact.md)
- [Convex set](../../convex-set.md)

## Proof depends on

- [The positively curved side of a surface is locally strictly convex](positively-curved-side-is-locally-strictly-convex.md), for the interior, the boundary and the local convexity of the solid
- [A closed region that is locally strictly convex at its boundary is strictly convex](local-strict-convexity-at-the-boundary-gives-strict-convexity.md), for the passage to global strict convexity

## Expansion

The proof, combining the two listed results, is in the pull-request description.

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§8D and 9F, pp.77–78 and 88–89 (properness and sides); §§12B–C, pp.105–108, in particular 12.7, 12.9 and Theorem 12.11. The comment on p.107 attributes the compact nonnegative-curvature result separately.
- [Paulin, *Introduction topologique à la géométrie*, Orsay M1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), §§8.2.3–4, pp.315–322, especially Proposition 8.8, for the normal derivative and its sign; not the global convexity criterion.
- The argument is derived here.
