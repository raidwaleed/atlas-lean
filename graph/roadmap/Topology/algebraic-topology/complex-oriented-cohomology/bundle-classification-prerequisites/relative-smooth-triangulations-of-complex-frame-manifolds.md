# Relative smooth triangulations of complex frame manifolds

Fix an integer $r > 0$. For each integer $n\ge r$, let

$$
V_r(\mathbb C^n)=\{Q\in\mathbb C^{n\times r}:Q^*Q=I_r\},
$$

where $Q^*$ is the conjugate transpose and $I_r$ is the identity. Give this space of
ordered orthonormal frames the subspace topology on matrices. Write $i_n$ for the
inclusion into $V_r(\mathbb C^{n+1})$ that appends a zero row.

There are finite simplicial complexes $K_n$ and homeomorphisms
$h_n:|K_n|\to V_r(\mathbb C^n)$ for all $n\ge r$ simultaneously, with the following properties:

- Each $K_n$ is a subcomplex of $K_{n+1}$, and $h_{n+1}|_{|K_n|}=i_n\circ h_n$.
  In particular the old simplices are retained without subdivision.
- On each closed simplex, $h_n$ extends to a smooth map from a neighborhood of the
  simplex in its real affine span to the frame manifold. Its differential on that span
  is injective at every point of the simplex, including its boundary.

Here $|K_n|$ denotes the geometric realization, obtained by gluing the closed Euclidean
simplices along their common faces.

## Depends on

- [The tautological complex bundle in the Grassmannian model](tautological-complex-bundle.md), for the finite frame spaces
- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md), of every order on the open extension domain.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), in real affine coordinates.

## Proof depends on

- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../../compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)

## Expansion

Separate the compatibility of the finite polyhedral models under zero padding from the
smoothness and injective differential of the map on each simplex.

## Sources

The simultaneous triangulation for these complex frame spaces is derived here.
