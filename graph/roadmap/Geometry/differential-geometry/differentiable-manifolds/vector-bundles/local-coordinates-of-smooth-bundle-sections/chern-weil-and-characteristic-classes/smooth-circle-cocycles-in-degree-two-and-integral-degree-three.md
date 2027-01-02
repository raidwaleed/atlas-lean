# Smooth circle cocycles in degree two and integral degree three

Let $M$ be a paracompact smooth manifold, with the Hausdorff,
finite-dimensional real manifold convention. Write $\mathcal R$ and
$\mathcal U(1)$ for the sheaves of smooth real-valued and circle-valued
functions on $M$, respectively, and $\underline{\mathbb Z}$ for the sheaf of
locally constant integers. The connecting map for

$$
0\longrightarrow\underline{\mathbb Z}\longrightarrow\mathcal R
\xrightarrow{t\mapsto\exp(2\pi i t)}\mathcal U(1)\longrightarrow 0
$$

identifies $H^2(M;\mathcal U(1))$ with $H^3(M;\mathbb Z)$, using sheaf
cohomology on the left and integral singular cohomology on the right.

On any good open cover $\mathcal V=(U_i)$, where every nonempty finite
intersection is contractible, the comparison maps

$$
\check H^2(\mathcal V;\mathcal U(1))\to H^2(M;\mathcal U(1)),\qquad
\check H^3(\mathcal V;\underline{\mathbb Z})\to H^3(M;\mathbb Z)
$$

are isomorphisms. For a smooth circle-valued Čech $2$-cocycle $\epsilon$,
choose smooth real functions $u_{ijk}$ on the triple intersections with
$\exp(2\pi i u_{ijk})=\epsilon_{ijk}$. Such choices exist, and the integer
cocycle representing the image on this cover is

$$
(\delta u)_{ijkl}=u_{jkl}-u_{ikl}+u_{ijl}-u_{ijk}.
$$

Here Čech cochains use all ordered tuples, including repetitions.

## Depends on

- [Smooth manifolds and the order of differentiability](../../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Locally finite open refinements](../../../../../../Topology/compactness/paracompact-spaces/locally-finite-open-refinements.md)
- [Contractible space](../../../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [The Čech complex of a presheaf](../../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-complex-of-a-presheaf.md)
- [Cohomology of an abelian sheaf](../../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)
- [Singular cohomology with coefficients in an abelian group](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

- [Equality of unit-circle exponentials](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Existence of smooth partitions of unity](../../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [The Godement sheaf is flasque](../../../../../../Topology/sheaves-on-spaces/flasque-sheaves/godement-sheaf-is-flasque.md)
- [Flasque sheaves are acyclic](../../../../../../Topology/sheaves-on-spaces/flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md)
- [Global sections of an acyclic sheaf resolution](../../../../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/sections-of-an-acyclic-sheaf-resolution.md)
- [The prism operator on singular chains](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/singular-chain-prism.md)
- [Small Chain inclusion quasi Iso ULift](../../../../../../Topology/not-yet-classified/quasi-iso/small-chain-inclusion-quasi-iso-ulift.md)
- [Delta bijective of acyclic middle](../../../../../../Topology/sheaves-on-spaces/flasque-sheaves/delta-bijective-of-acyclic-middle.md)
- [Čech comparison for an acyclic covering](../../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-comparison-for-acyclic-coverings.md)

## Sources

- Michael K. Murray, *An Introduction to Bundle Gerbes*, in *The Many Facets of Geometry* (2010), for the smooth circle sheaf and the integral cohomology convention (not read; unverified).
- The result is derived here.
