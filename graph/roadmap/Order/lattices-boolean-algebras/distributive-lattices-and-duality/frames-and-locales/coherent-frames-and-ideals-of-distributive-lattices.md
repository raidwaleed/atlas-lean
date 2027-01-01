# Coherent frames and ideals of bounded distributive lattices

An element $c$ of a complete lattice $L$ is *compact* if for every subset $S$ of $L$ with $c \le \bigvee S$ there is a finite subset $T$ of $S$ with $c \le \bigvee T$. Let $K(L)$ be the set of the compact elements of $L$, with the order of $L$. A frame $L$, that is, a complete lattice in which binary meets distribute over arbitrary joins, is called *coherent* if its greatest element is compact, $c \wedge d$ is compact for all compact $c, d \in L$, and every element of $L$ is a join of compact elements.

For a bounded distributive lattice $D$, in which the least and the greatest element may be equal, let $\operatorname{Idl}(D)$ be the set of the ideals of $D$, that is, of the subsets that contain the least element, contain $a \vee b$ for all members $a$ and $b$, and contain every element below a member; it is ordered by inclusion.

A complete lattice $L$ is a coherent frame if and only if it is isomorphic, as an ordered set, to $\operatorname{Idl}(D)$ for some bounded distributive lattice $D$. In this case $K(L)$ is a bounded distributive lattice, it is isomorphic to $D$, and $a \mapsto \{c \in K(L) : c \le a\}$ is an isomorphism of ordered sets from $L$ onto $\operatorname{Idl}(K(L))$.

## Expansion

Let $D$ be a bounded distributive lattice. In $\operatorname{Idl}(D)$ meets are intersections, and the join of a family of ideals consists of the elements below a join of finitely many members of the ideals. If $x$ lies in an ideal $I$ and $x \le a_1 \vee \dots \vee a_n$, then $x = (x \wedge a_1) \vee \dots \vee (x \wedge a_n)$; this gives the distributive law of a frame. The compact elements are exactly the principal ideals $\{x : x \le a\}$ with $a \in D$: a principal ideal is compact by the description of joins, every ideal is the join of the principal ideals that it contains, and a finite join of principal ideals is principal. The intersection of the principal ideals of $a$ and $b$ is that of $a \wedge b$. So $\operatorname{Idl}(D)$ is a coherent frame, and its compact elements form a lattice isomorphic to $D$.

Conversely, let $L$ be a coherent frame. A finite join of compact elements is compact in every complete lattice. So $K(L)$ contains the least and the greatest element and is closed under finite joins and meets of $L$; it is a bounded distributive lattice. Since $a$ is the join of the compact elements below $a$, the map in the statement preserves and reflects the order. If $I$ is an ideal of $K(L)$ with join $a$ in $L$, then every compact $c \le a$ lies below a join of finitely many members of $I$, so $c \in I$. Hence the map is onto. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Johnstone's book for coherent frames and ideals of distributive lattices, compare the definition and the statement with it and give the place.

## Depends on

- [Locales as the opposite of frames](../../../../Topology/categorical-topology/locales-and-the-frame-of-open-sets/locales-as-the-opposite-of-frames.md), for frames
- [Complete lattice](../../complete-lattices-and-infinite-joins/complete-lattice.md), for arbitrary joins
- [Bounded lattice: a lattice with a least element 0 and a greatest element 1](../../bounded-lattice.md), for $D$
- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../distributive-lattice.md), for $D$
- [Boolean generators in a complete lattice](../../boolean-and-heyting-algebras/boolean-generators-in-a-complete-lattice/boolean-generators-in-a-complete-lattice.md), for the definition of a compact element

- [Distributivity and modularity of the ideal lattice](../../ideals-galois-connections-and-modular-lattices/ideal-lattice-distributive-and-modular.md), for nonempty lower sets closed under binary joins, which in a bounded lattice necessarily contain zero

## Proof depends on

None.

## Sources

- P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics 3, Cambridge University Press, 1982 (not read; unverified).
