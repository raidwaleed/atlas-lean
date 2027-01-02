# Classification of path-connected covering spaces by conjugacy classes of subgroups

Let $X$ be a path-connected, locally path-connected and semilocally simply connected space, and let $x_0 \in X$. Assign to each covering space $p\colon \widetilde X \to X$ with $\widetilde X$ path-connected the conjugacy class of the subgroup $p_*\bigl(\pi_1(\widetilde X, \tilde x_0)\bigr)$ of $\pi_1(X, x_0)$, for a point $\tilde x_0 \in p^{-1}(x_0)$; here path-connected spaces are nonempty, so the fibre $p^{-1}(x_0)$ is nonempty. This conjugacy class does not depend on the choice of $\tilde x_0$, and the assignment gives a bijection from the set of isomorphism classes of path-connected covering spaces of $X$ onto the set of conjugacy classes of subgroups of $\pi_1(X, x_0)$.

## Depends on

- [Covering map](covering-map.md)
- [Isomorphism of covering spaces](covering-space-isomorphism.md)
- [Semilocally simply connected space](semilocally-simply-connected-space.md)
- [Conjugate subgroup](../../../GroupTheory/subgroup-embedding/polynormal-and-paranormal-subgroups/conj-subgroup.md)
- [Image subgroup of a group homomorphism](../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)
- [Conjugacy class of a subgroup](../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/conjugate-subgroups.md)
- [The fundamental groupoid](../homotopy-theory/fundamental-groupoid.md): $\pi_1(X, x_0)$ is the group of its arrows from $x_0$ to itself, and a map induces homomorphisms of these groups.
- [Path in a topological space](../homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Fundamental group](../fundamental-group/fundamental-group.md)
- [Homomorphism of fundamental groups induced by a map](../homotopy-theory/fundamental-group-map.md)
- [Path-connected space](../../general-topology/connectedness/path-connected-space.md)
- [Locally path-connected space](../../general-topology/connectedness/locally-path-connected-spaces/a-basis-of-path-connected-neighbourhoods.md)

## Proof depends on

- [Surjectivity of a covering map over a preconnected base](surjective.md)
- [Classification of based path-connected covering spaces by subgroups](galois-correspondence-based-coverings.md)
- [The image subgroups over a fibre form a conjugacy class](../../not-yet-classified/basepoint-conjugacy/fiber-ranges-eq-conjugates.md): the class does not depend on $\tilde x_0$, and all of its members occur. The conjugating element comes [from a path in $\widetilde X$ between the two points](../../not-yet-classified/basepoint-conjugacy/range-map-of-eq-of-fiber-path.md) or [from the lift of a loop](../../not-yet-classified/basepoint-conjugacy/range-map-of-eq-monodromy.md). Hatcher writes the loop that runs first on the left, the reverse of the order on the [fundamental group](../fundamental-group/fundamental-group.md) page. With his order, a path from $\tilde x_0$ to $\tilde x_1$ whose image has the class $g$ gives $p_*\bigl(\pi_1(\widetilde X, \tilde x_1)\bigr) = g^{-1}\, p_*\bigl(\pi_1(\widetilde X, \tilde x_0)\bigr)\, g$.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), the author's online edition, §1.3, Theorem 1.38 (second statement), p. 67; the independence of the base point is shown in its proof, pp. 67–68.
