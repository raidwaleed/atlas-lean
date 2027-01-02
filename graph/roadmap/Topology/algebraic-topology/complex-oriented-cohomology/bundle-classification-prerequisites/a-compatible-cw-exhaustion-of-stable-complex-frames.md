# A compatible CW exhaustion of stable complex frames

Fix an integer $r > 0$. Let $V_r(\mathbb C^{r+k})$ be the space of ordered orthonormal
$r$-frames with its usual matrix topology. Form the union

$$
V_r(\mathbb C^\infty)=\bigcup_{k\ge 0}V_r(\mathbb C^{r+k})
$$

by appending zero coordinates, starting at $k=0$. Give it the weak direct-limit topology:
a set is open if and only if its intersection with every finite stage is open there.

Take [relative smooth triangulations of the frame manifolds](relative-smooth-triangulations-of-complex-frame-manifolds.md)
that keep each preceding stage as a subcomplex without subdivision. The open simplices
of their union give a CW structure with exactly this topology. Every stage is a finite
subcomplex, and $V_r(\mathbb C^\infty)$ is contractible.

## Depends on

- [Relative smooth triangulations of complex frame manifolds](relative-smooth-triangulations-of-complex-frame-manifolds.md)
- [The tautological complex bundle in the Grassmannian model](tautological-complex-bundle.md)
- [Direct limit of topological spaces](../../../general-topology/direct-limits-of-topological-spaces/space.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Subcomplex of a CW complex](../../homotopy-theory/cw-subcomplex.md)
- [Contractible space](../../homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)

## Proof depends on

- [Compact subsets of CW complexes lie in finite subcomplexes](../../homotopy-theory/homotopy-groups-of-spheres/cw-compact-subset-finite-subcomplex.md)
- [Connectivity of finite complex Stiefel manifolds](complex-stiefel-connectivity.md)
- [Weak homotopy equivalence](../../homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md)
- [Whitehead’s theorem for CW complexes](../../homotopy-theory/higher-homotopy-groups/whitehead-theorem.md)
- [Homotopy of continuous maps](../../homotopy-theory/homotopy.md) and [product with a locally compact factor](../../../not-yet-classified/quotient-product/prod-map-left.md), for a direct contraction

## Expansion

Distinguish the weak topology on the union from the topology of any one stage.
Separate the passage from finite-stage connectivity to weak contractibility from the
passage to a contraction.

## Sources

The CW exhaustion and contractibility are derived here. For the direct-limit model:

- Haynes Miller, *Algebraic Topology II*, MIT OpenCourseWare 18.906, Spring 2020, [Chapter 3](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch3/), §19, pp. 64–65 (not read; unverified).
