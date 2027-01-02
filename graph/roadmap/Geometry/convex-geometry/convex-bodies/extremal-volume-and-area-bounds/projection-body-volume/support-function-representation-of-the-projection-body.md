# Support-function representation of the projection body

Let $n\ge2$ be an integer and let $K\subset\mathbb R^n$ be the convex hull of finitely
many points. Assume $K$ has nonempty interior. For each facet $F$ of $K$ (a face of
dimension $n-1$), let $v_F=A_F\nu_F$, where $A_F$ is its Euclidean
$(n-1)$-volume in its affine hull and $\nu_F$ is its outward unit normal.

For a unit vector $u$, let $b_K(u)$ be the Euclidean $(n-1)$-volume of the orthogonal
projection of $K$ onto $u^\perp$. Define the projection body by

$$
\Pi K=\{x\in\mathbb R^n:\langle u,x\rangle\le b_K(u)\text{ for every unit }u\}.
$$

Then $\Pi K$ equals the Minkowski sum of the closed segments indexed by the facets:

$$
\Pi K=Z,\qquad Z=\sum_F[-v_F/2,v_F/2]
=\left\{\sum_F t_F v_F:-\tfrac12\le t_F\le\tfrac12\text{ for every }F\right\}.
$$

Its support function satisfies $\max_{z\in Z}\langle u,z\rangle=b_K(u)$ for every unit $u$.
Parallel facets contribute separate segments.

## Depends on

- [Two measures of a shadow give the same projection body](shadow-measures-and-the-projection-body.md)
- [Faces of a convex polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Dimension of a polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)
- [A polytope has finitely many faces](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces-finite.md)
- [Transporting volume from vectors to points](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/transporting-volume-to-an-affine-space.md)
- [Support function](../../../exposed-and-extreme-faces/straszewicz-s-theorem/supp-func.md)

## Proof depends on

- [Two-ended fibre count for polytope brightness](two-ended-fibre-count-for-polytope-brightness.md)
- [Maximizers of a continuous linear functional on a Minkowski sum](../../../exposed-and-extreme-faces/to-exposed-add.md)
- [Strict separation of a point from a closed convex set](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Expansion

Distinguish the support maximum on the segment sum from the identification of that sum with the intersection of the brightness half-spaces.

## Sources

The result is derived here.
