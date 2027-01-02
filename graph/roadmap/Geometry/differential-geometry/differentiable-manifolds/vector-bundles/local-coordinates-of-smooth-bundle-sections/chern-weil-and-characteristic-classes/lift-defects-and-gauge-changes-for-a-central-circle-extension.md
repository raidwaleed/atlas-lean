# Lift defects and gauge changes for a central circle extension

Let $1\to\mathrm U(1)\to\widehat G\xrightarrow{\pi}G\to1$ be a central
extension of Lie groups and $P\to M$ a smooth principal right $G$-bundle
on a paracompact smooth manifold. Use the Hausdorff, finite-dimensional
real manifold convention. Every open cover admits a good refinement
trivializing $P$, where good means that every nonempty finite intersection
is contractible. Choose smooth local sections $s_i$ on such a cover $(U_i)$.
Write $s_j=s_i g_{ij}$, so that $g_{ij}g_{jk}=g_{ik}$.

The $g_{ij}$ admit smooth lifts $h_{ij}$ through $\pi$ on the double
intersections. For any such lifts the defects

$$
\epsilon_{ijk}=h_{jk}h_{ik}^{-1}h_{ij}
$$

form a Čech $2$-cocycle for the sheaf $\mathcal U(1)$ of smooth circle-valued
functions. Use all ordered tuples, including repetitions, with the alternating
Čech differential $\delta$ starting with a positive sign.

Replacing $h_{ij}$ by $b_{ij}h_{ij}$ for a smooth circle-valued $1$-cochain
$b$ multiplies $\epsilon$ by $\delta b$. For a change of sections to $s_i a_i$,
each smooth $a_i:U_i\to G$ has a smooth lift $A_i$. The new transitions
lifted by $A_i^{-1}h_{ij}A_j$ give the same defects. Thus the Čech class is
independent of sections and lifts. Classes from any two such covers agree
on every common good refinement, and such refinements exist.

## Depends on

- [Principal G-bundle and connection one-form](principal-bundle-and-connection-form.md)
- [Locally finite open refinements](../../../../../../Topology/compactness/paracompact-spaces/locally-finite-open-refinements.md)
- [Contractible space](../../../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [The Čech complex of a presheaf](../../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-complex-of-a-presheaf.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Existence of Riemannian metrics](../../../riemannian-geometry/spaces-of-riemannian-metrics/riemannian-metric-existence.md)
- [Maximal geodesics and smooth dependence on initial data](../../../riemannian-geometry/geodesic-flow/maximal-geodesic-from-initial-data.md)
- [The differential at zero and normal neighbourhoods](../../../riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Inverse function theorem](../../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Michael K. Murray, *An Introduction to Bundle Gerbes*, in *The Many Facets of Geometry* (2010), for the smooth coefficient sheaf and defect convention (not read; unverified).
- The result is derived here.
