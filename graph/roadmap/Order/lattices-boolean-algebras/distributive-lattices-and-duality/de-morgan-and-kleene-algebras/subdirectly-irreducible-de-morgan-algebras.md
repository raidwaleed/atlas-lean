# Subdirectly irreducible De Morgan algebras

A *De Morgan algebra* is an algebra $(D; \wedge, \vee, \sim, 0, 1)$ such that $(D; \wedge, \vee)$ is a distributive lattice with least element $0$ and greatest element $1$, and ${\sim}{\sim} x = x$ and ${\sim}(x \wedge y) = {\sim} x \vee {\sim} y$ for all $x, y \in D$. One-element algebras are allowed. Three examples are

- the chain $B_2$ with $0 < 1$, where ${\sim} 0 = 1$ and ${\sim} 1 = 0$,
- the chain $K_3$ with $0 < u < 1$, where ${\sim} 0 = 1$, ${\sim} u = u$ and ${\sim} 1 = 0$,
- the lattice $M_4 = \{0, a, b, 1\}$ with $a \wedge b = 0$ and $a \vee b = 1$, where ${\sim} 0 = 1$, ${\sim} a = a$, ${\sim} b = b$ and ${\sim} 1 = 0$.

An algebra is *subdirectly irreducible* if among its congruences other than the identity relation there is a least one; so it has at least two elements.

Then a De Morgan algebra is subdirectly irreducible if and only if it is isomorphic to $B_2$, $K_3$ or $M_4$.

## Expansion

Identify $M_4$ with the set of the pairs $(p, q)$ of truth values, ordered componentwise, where ${\sim}(p, q) = (\text{not } q, \text{not } p)$. For a prime filter $P$ of a De Morgan algebra $D$, the map that sends $x$ to the pair of the truth values of $x \in P$ and of ${\sim} x \notin P$ is a homomorphism $D \to M_4$. Any two different elements of $D$ are separated by a prime filter, so the kernels of these homomorphisms have the identity relation as their intersection. If $D$ is subdirectly irreducible, one of these kernels is therefore the identity relation, and $D$ is isomorphic to a subalgebra of $M_4$. The subalgebras of $M_4$ are $\{0, 1\}$, $\{0, a, 1\}$, $\{0, b, 1\}$ and $M_4$, and the second and the third are isomorphic to $K_3$. Conversely, in each of the three algebras $B_2$, $K_3$ and $M_4$ a congruence that identifies two different elements also identifies $0$ and $1$, and so all elements. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Kalman for the subdirectly irreducible distributive lattices with involution, and in the book of Balbes and Dwinger for De Morgan algebras, compare the statement, the role of the constants $0$ and $1$ and the convention for algebras with one element with them and give the places.

## Depends on

- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../distributive-lattice.md)
- [Bounded lattice: a lattice with a least element 0 and a greatest element 1](../../bounded-lattice.md)
- [Algebras of a finite type](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md)
- [Congruences of an algebra](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md)
- [Subdirectly irreducible algebras](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/subdirectly-irreducible-algebras.md)

## Proof depends on

- [Prime ideal theorem for distributive lattices](../../boolean-and-heyting-algebras/a-prime-ideal-separates-disjoint-ideals-and-filt/prime-ideal-theorem-for-distributive-lattices.md)
- [Filter of a lattice: a nonempty up-set closed under binary meets; it is proper if it is not the whole lattice](../../../filters/lattice-filter.md)

## Sources

- J. A. Kalman, *Lattices with involution*, Transactions of the American Mathematical Society 87 (1958), 485–491 (not read; unverified).
- R. Balbes and Ph. Dwinger, *Distributive Lattices*, University of Missouri Press, 1974 (not read; unverified).
