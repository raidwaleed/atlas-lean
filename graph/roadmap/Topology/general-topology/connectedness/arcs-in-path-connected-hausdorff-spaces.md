# Arcs in path-connected Hausdorff spaces

Let $X$ be a path-connected Hausdorff space, and let $x$ and $y$ be two different points of $X$. Then there is an *arc* in $X$ from $x$ to $y$: a map $\gamma : [0, 1] \to X$ with $\gamma(0) = x$ and $\gamma(1) = y$ that is a homeomorphism from $[0, 1]$ onto its image, where the image has the subspace topology of $X$.

## Expansion

Let $f : [0, 1] \to X$ be a path from $x$ to $y$. Consider the closed sets $C \subseteq [0, 1]$ that contain $0$ and $1$ and are such that $f(a) = f(b)$ for every connected component $(a, b)$ of $[0, 1] \setminus C$. By Zorn's lemma there is a minimal one, because the intersection of a nonempty chain of such sets is again one. Indeed, by compactness each compact subinterval of a gap $(a, b)$ of the intersection misses some member of the chain, so there are gaps of members whose ends tend to $a$ and $b$, and $f(a) = f(b)$ follows by continuity, since $X$ is Hausdorff. For minimal $C$, two different points of $C$ with the same image under $f$ are the ends of one component of $[0, 1] \setminus C$. Change $f$ on the closure of each component $(a, b)$ to the constant $f(a)$. The new map $g$ is continuous: for $c \in C$ and a point $t$ of a component of $[0, 1] \setminus C$, an end of this component lies between $c$ and $t$ or is $c$, and it has the image $g(t)$. So $g$ is a path from $x$ to $y$, and each of its nonempty fibres is a point or one of the intervals $[a, b]$. Order the fibres from left to right, and give the set $L$ of the fibres the order topology. The projection $q : [0, 1] \to L$ is continuous, since the inverse images of open rays are open. So $L$ is compact and connected, and it has two different end points. Between any two fibres there is a fibre that contains a rational number, since the two are disjoint closed intervals or points. So the fibres that contain a rational number, without the two end points of $L$, form a countable dense order without end points. By Cantor's theorem it is isomorphic to the set of the rational numbers in $(0, 1)$. Suprema extend this isomorphism to an isomorphism of ordered sets from $L$ onto $[0, 1]$, because both orders are complete and the two countable subsets are dense in them. Its composite with $q$ is a continuous nondecreasing surjection $h : [0, 1] \to [0, 1]$ with the same fibres as $g$. Then $g = \gamma \circ h$ for an injective continuous map $\gamma$, which is an arc since $[0, 1]$ is compact and $X$ is Hausdorff. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the books of Engelking and Willard for arcwise connectedness of path-connected Hausdorff spaces, compare the statement with it and give the places.

## Depends on

- [Path-connected space](path-connected-space.md)
- [Path in a topological space](../../algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Hausdorff space](../hausdorff-separation/hausdorff-space.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Cantor's isomorphism theorem for countable dense orders](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/cantor-s-isomorphism-theorem-for-countable-dense/cantor-s-isomorphism-theorem-for-countable-dense.md)
- [A continuous surjection from a compact space to a Hausdorff space is quotient](../../compactness/maps-from-compact-to-hausdorff/quotient-map.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)

## Sources

- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
- S. Willard, *General Topology*, Addison-Wesley, 1970 (not read; unverified).
