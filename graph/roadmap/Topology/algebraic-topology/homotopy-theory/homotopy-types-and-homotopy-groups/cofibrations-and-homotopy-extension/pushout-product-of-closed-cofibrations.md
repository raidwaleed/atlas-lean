# The pushout-product of two closed cofibrations

Let $X$ and $Y$ be topological spaces, and let $A \subseteq X$ and $B \subseteq Y$ be closed subspaces, which may be empty, such that the inclusions $A \to X$ and $B \to Y$ are cofibrations. Give $X \times Y$ the product topology. Then the subspace

$$(X \times B) \cup (A \times Y)$$

is closed in $X \times Y$, and its inclusion into $X \times Y$ is a cofibration.

## Expansion

Choose for $(X, A)$ continuous maps $u : X \to [0, 1]$ and $h : X \times [0, 1] \to X$ with $A = u^{-1}(0)$, $h(x, 0) = x$, $h(a, t) = a$ for $a \in A$, and $h(x, t) \in A$ whenever $t > u(x)$, and choose $v$ and $k$ for $(Y, B)$ in the same way. For the product take the function $w(x, y) = \min(u(x), v(y))$ and the homotopy that sends $(x, y)$ at the time $t$ to

$$\bigl( h(x, \min(t, v(y))), \ k(y, \min(t, u(x))) \bigr).$$

The zero set of $w$ is the union in the statement, the homotopy fixes its points, and at every time $t > w(x, y)$ the point $(x, y)$ has reached the union. By the characterisation of closed cofibrations these two maps show that the inclusion is a cofibration. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Steenrod for the product of two neighbourhood deformation retract pairs, and in the second article of Strøm for products of cofibrations, compare the statement and the topology of the product with them and give the places.

## Depends on

- [Cofibrations and homotopy extension](../../cofibration.md)
- [Closed set](../../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Subspace topology](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Product topology](../../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Closed cofibrations and neighbourhood deformation retract pairs](closed-cofibrations-and-ndr-pairs.md)

## Sources

- N. E. Steenrod, *A convenient category of topological spaces*, Michigan Mathematical Journal 14 (1967), 133–152 (not read; unverified).
- A. Strøm, *Note on cofibrations II*, Mathematica Scandinavica 22 (1968), 130–142 (not read; unverified).
