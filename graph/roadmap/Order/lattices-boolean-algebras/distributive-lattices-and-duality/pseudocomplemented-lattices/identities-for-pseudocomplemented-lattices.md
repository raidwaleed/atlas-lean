# Identities for pseudocomplemented lattices

Let $L$ be a [lattice](../../lattice-order.md), let $0$ be an element of $L$, and let $x \mapsto x^*$ be a map from $L$ to $L$. It is not assumed that $L$ is distributive or that $0$ is the least element, and $L$ may have only one element. Then the following are equivalent.

1. The element $0$ is the least element of $L$, and for every $x \in L$ the element $x^*$ is the pseudocomplement of $x$: the greatest element $z$ of $L$ with $x \wedge z = 0$.
2. For all $x, y \in L$,

    $$0 \wedge x = 0, \qquad x \wedge (x \wedge y)^* = x \wedge y^*, \qquad x \wedge 0^* = x, \qquad 0^{**} = 0.$$

Since lattices are described by identities for $\vee$ and $\wedge$, the pseudocomplemented lattices with the operations $\vee$, $\wedge$, ${}^*$ and $0$ form a [variety](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md).

## Expansion

If the first condition holds, then the first identity holds, because $0$ is the least element. Moreover, $x \wedge (x \wedge y)^*$ is disjoint from $y$, so it is below $y^*$, and $y^* \le (x \wedge y)^*$ because $y^*$ is disjoint from $x \wedge y$. This gives the second identity. The element $0^*$ is the greatest element of $L$, and this gives the other two. Conversely, let the identities hold. The first one says that $0$ is the least element. The second one with $y = 0^*$, together with the other three, gives $x \wedge x^* = x \wedge 0^{**} = 0$. If $x \wedge z = 0$, then the second and the third identity give $z = z \wedge 0^* = z \wedge (z \wedge x)^* = z \wedge x^*$, so $z \le x^*$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Balbes and Dwinger for the identities that describe pseudocomplemented lattices, compare the list of identities with it and give the place.

## Depends on

- [Lattice: an ordered set in which every two elements have a join and a meet](../../lattice-order.md)
- [Varieties of algebras](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md)
- [Least element of a subset S of a partially ordered set: an element m of S with m ≤ s for every s in S](../../../ordered-sets/least-element.md)
- [Greatest element of a subset S of a partially ordered set: an element m of S with s ≤ m for every s in S](../../../ordered-sets/greatest-element.md)

## Proof depends on

None.

## Sources

- R. Balbes and P. Dwinger, *Distributive Lattices*, University of Missouri Press, 1974 (not read; unverified).
- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser, 2011 (not read; unverified).
