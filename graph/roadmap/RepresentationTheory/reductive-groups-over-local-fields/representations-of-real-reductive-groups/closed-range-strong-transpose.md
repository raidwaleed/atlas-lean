# Closed range and openness of a strong transpose

Let $E$ and $F$ be complex Fréchet spaces, that is, complete metrizable Hausdorff locally convex spaces. Suppose every closed bounded subset of $F$ is compact. A subset is bounded if each neighbourhood of zero absorbs it.

For $X=E,F$ let $X'_b$ be its continuous complex dual with the strong topology, given by the seminorms

$$
p_B(\lambda)=\sup_{x\in B}|\lambda(x)|
$$

for nonempty bounded subsets $B$ of $X$. Call a continuous linear map a topological homomorphism if it is open onto its image with the subspace topology.

If $T:E\to F$ is a topological homomorphism, then its transpose

$$
T':F'_b\longrightarrow E'_b,\qquad \lambda\longmapsto\lambda\circ T
$$

is a topological homomorphism with closed image

$$
\{\mu\in E'_b:\mu(x)=0\text{ for every }x\in\ker T\}.
$$

## Depends on

- [Fréchet and DF spaces: core results](../../../Analysis/banach-spaces/topological-vector-spaces/frechet-spaces-and-df-spaces/core-results.md), for Fréchet spaces
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Absorption of a set by every zero neighbourhood](../../../Topology/topological-modules/von-neumann-bounded-sets/absorption-of-a-set-by-every-zero-neighbourhood.md)
- [Duality of locally convex spaces: core results](../../../Analysis/banach-spaces/topological-vector-spaces/duality-of-locally-convex-spaces/core-results.md), item 1, for uniform convergence on bounded sets
- [Casselman–Wallach representations of a real reductive group](casselman-wallach-representations-of-a-real-reductive-group.md), for the quotient formulation of a topological homomorphism

## Proof depends on

- [Locally convex spaces: core results](../../../Analysis/banach-spaces/duality-and-weak-topologies/locally-convex-spaces/locally-convex-spaces-core-results.md), item 4, for a countable family of defining seminorms
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md), for finite approximations to a compact subset of the image
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md), on the underlying real space, for extension with a bound on a compact set

## Expansion

Separate the lifting of compact subsets of the image to bounded subsets of the domain from the extension of functionals with control on a bounded set. Keep the strong topologies on both duals.

## Sources

- The statement and proof are derived here.
