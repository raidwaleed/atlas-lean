# Volume of a projection body by indexed facet determinants

Let $n\ge1$ be an integer and $(v_j)_{j\in J}$ a finite indexed family in $\mathbb R^n$.
The $n$-dimensional Lebesgue volume of the Minkowski sum of the closed segments is

$$
\left|\sum_{j\in J}[-v_j/2,v_j/2]\right|
=\sum_{I\subseteq J,\ |I|=n}\bigl|\det(v_j:j\in I)\bigr|.
$$

The sum of segments consists of all sums $\sum_j t_jv_j$ with $|t_j|\le1/2$.
The empty sum of segments is $\{0\}$. No spanning assumption is needed: both sides
are zero when the vectors span a proper subspace. The determinant uses the selected
vectors as columns in any order. Equal, parallel and zero vectors keep their indices.

In particular, let $n\ge2$ and let $K\subset\mathbb R^n$ be the convex hull of finitely
many points. Assume $K$ has nonempty interior and let $\mathcal F$ be its faces of
dimension $n-1$. For each facet $F\in\mathcal F$ put $v_F=A_F\nu_F$,
where $A_F$ is Euclidean $(n-1)$-volume in the facet hyperplane and $\nu_F$ is the
outward unit normal. For unit $u$ write $b_K(u)$ for the Euclidean $(n-1)$-volume of
the orthogonal projection of $K$ onto $u^\perp$. The projection body
$\Pi K=\{x:\langle u,x\rangle\le b_K(u)\text{ for every unit }u\}$ has volume

$$
|\Pi K|=\sum_{I\subseteq\mathcal F,\ |I|=n}\bigl|\det(v_F:F\in I)\bigr|.
$$

Each unordered choice of $n$ facets occurs once, including choices with parallel facets.

## Depends on

- [Two measures of a shadow give the same projection body](shadow-measures-and-the-projection-body.md)
- [Faces of a convex polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Dimension of a polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)
- [A polytope has finitely many faces](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces-finite.md)
- [Transporting volume from vectors to points](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/transporting-volume-to-an-affine-space.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Support-function representation of the projection body](support-function-representation-of-the-projection-body.md)
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Lebesgue measure of a closed interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)

## Expansion

Separate the change in volume under addition of a single segment from the determinant sum in the projected space. Include singleton fibres and families of deficient rank.

## Sources

The result is derived here.
