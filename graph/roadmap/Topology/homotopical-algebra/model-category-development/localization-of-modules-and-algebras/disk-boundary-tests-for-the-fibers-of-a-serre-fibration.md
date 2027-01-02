# Disk boundary tests for the fibers of a Serre fibration

Let $q:X\to Y$ be a Serre fibration of spaces. Put
$b_n:\partial D^n\hookrightarrow D^n$ for $n\ge0$, with
$\partial D^0=\varnothing$. For every integer $d\ge0$, the following
are equivalent:

1. $q$ has the right lifting property against all $b_n$ with $0\le n\le d$.
2. Every fiber of $q$ is nonempty and, if $d\ge1$, is $(d-1)$-connected.

In particular $q$ is a weak homotopy equivalence if and only if it
has the right lifting property against every $b_n$. The tests include
fibers over all points of $Y$, not just the image of $q$.

## Depends on

- [Serre fibrations](../../../algebraic-topology/homotopy-theory/serre-fibration.md)
- [The disk and its boundary as a pair](../../../not-yet-classified/disk-boundary/disk-boundary-pair.md)
- [A diagonal in every commutative square](../../../../CategoryTheory/morphism-and-object-properties/lifting-properties-and-factorization-systems/the-lifting-property-for-two-arrows/definition.md)
- [n-connected space: a nonempty space X with π_i(X, x_0) = 0 for 0 ≤ i ≤ n and every basepoint x_0](../../../algebraic-topology/homotopy-theory/higher-homotopy-groups/n-connected-space.md)
- [Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0](../../../algebraic-topology/homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md)

## Proof depends on

- [Lifting a disk homotopy with prescribed boundary values](../../../algebraic-topology/spectral-sequences/relative-disk-lifting.md)
- [Long exact sequence of homotopy groups of a Serre fibration](../../../algebraic-topology/stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/fibration-homotopy-long-exact-sequence.md): item 2, including the pointed sets of components.
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../../../algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [Path component of a point](../../../general-topology/path-component.md)
- [Homotopy relative to a subset](../../../algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-relative-subset.md)
- [The quotient of the closed disk by its boundary sphere is a sphere](../../../algebraic-topology/homotopy-theory/cones-and-suspensions/disk-modulo-boundary-sphere.md)

## Expansion

For a nonconstant base disk, contract it to its center, keeping track
of a lift on the boundary. The lifted boundary at the end must extend
inside a single fiber. The return homotopy prescribes the entire side
of the cylinder, not just its bottom.

## Sources

The argument is derived here.
