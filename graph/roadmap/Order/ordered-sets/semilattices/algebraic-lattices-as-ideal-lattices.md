# Algebraic lattices and ideals of join semilattices

Let $L$ be a complete lattice. An element $c \in L$ is *compact* if for every subset $T \subseteq L$ with $c \le \sup T$ there is a finite subset $T' \subseteq T$ with $c \le \sup T'$. The lattice $L$ is *algebraic* if each of its elements is the supremum of a set of compact elements.

Let $S$ be a join semilattice with a least element $0$. An *ideal* of $S$ is a subset $I$ with $0 \in I$ such that $a \vee b \in I$ for all $a, b \in I$, and such that $a \in I$ whenever $a \le b$ and $b \in I$. Let $\operatorname{Id}(S)$ be the set of the ideals of $S$, ordered by inclusion.

Then a partially ordered set is an algebraic lattice if and only if it is isomorphic to $\operatorname{Id}(S)$ for some join semilattice $S$ with a least element.

More precisely, if $L$ is an algebraic lattice and $K$ is the set of its compact elements with the order of $L$, then $K$ is a join semilattice with a least element, and $a \mapsto \{ c \in K : c \le a \}$ is an isomorphism of partially ordered sets from $L$ onto $\operatorname{Id}(K)$.

## Expansion

Intersections of ideals are ideals, so $\operatorname{Id}(S)$ is a complete lattice. The supremum of a set of ideals consists of the elements below the join of finitely many elements of their union, where the empty join is $0$. So each ideal $\{ x \in S : x \le s \}$ is a compact element of $\operatorname{Id}(S)$, and every ideal is the supremum of the ideals of this form that it contains. Now let $L$ be algebraic. The least element of $L$ is compact, and so is the join of two compact elements. For $a \in L$ the set $\{ c \in K : c \le a \}$ is an ideal of $K$ with supremum $a$, so the map is injective, and it preserves and reflects the order. If $I$ is an ideal of $K$ and $c \in K$ with $c \le \sup I$, then $c$ is below the join of finitely many elements of $I$, and so $c \in I$. So $I$ is the image of $\sup I$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grätzer's book for algebraic lattices as ideal lattices of join semilattices with zero, compare the definitions and the statement with it and give the place.

## Depends on

- [Complete lattice](../../lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md), for suprema of all subsets
- [Join semilattices](../../lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/join-semilattices/join-semilattices.md), for the semilattice $S$
- [Partially ordered set](../preorders-partial-orders-and-bounds/partial-order.md), for isomorphisms of ordered sets
- [Least element of a subset S of a partially ordered set: an element m of S with m ≤ s for every s in S](../least-element.md), for the element $0$ of $S$

## Proof depends on

None.

## Related topics

- [Distributivity and modularity of the ideal lattice](../../lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/ideal-lattice-distributive-and-modular.md)

## Sources

- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser, 2011 (not read; unverified).
