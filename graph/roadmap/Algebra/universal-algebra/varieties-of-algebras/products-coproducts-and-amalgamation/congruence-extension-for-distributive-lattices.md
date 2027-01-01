# Congruence extension for distributive lattices

Let $L$ be a distributive lattice, $M$ a sublattice of $L$ and $\theta$ a congruence of the lattice $M$. Then there is a congruence $\psi$ of the lattice $L$ whose restriction to $M$ is $\theta$:

$$\psi \cap (M \times M) = \theta.$$

No least or greatest element of $L$ or $M$ is assumed, and where such an element exists, it need not be the same for $L$ and $M$.

## Expansion

For a prime ideal $Q$ of $L$, the relation that holds between $x$ and $y$ if both or neither lie in $Q$ is a congruence $\psi_Q$ of $L$. Let $a, b \in M$ with $(a, b) \notin \theta$. In the distributive lattice $M / \theta$ the prime ideal theorem gives a prime ideal that contains exactly one of the classes of $a$ and $b$. Its preimage $P$ in $M$ is a prime ideal of $M$ and a union of classes of $\theta$. The elements $x \in L$ with $x \le p$ for some $p \in P$ form an ideal of $L$, the elements $x \in L$ with $q \le x$ for some $q \in M \setminus P$ form a filter of $L$, and the two are disjoint. By the prime ideal theorem in $L$ there is a prime ideal $Q$ of $L$ with $Q \cap M = P$. Then $\theta$ is contained in $\psi_Q$, and $(a, b) \notin \psi_Q$. The intersection of the congruences $\psi_Q$ obtained in this way for all such pairs, read as $L \times L$ if there is no such pair, is a congruence with the required restriction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grätzer's book for the congruence extension property of distributive lattices, compare the statement with it and give the place.

## Depends on

- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../../../Order/lattices-boolean-algebras/distributive-lattice.md)
- [Sublattices](../../../../Order/lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/sublattices/sublattices.md)
- [Lattice congruences](../../../../Order/lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/lattice-congruences/lattice-congruences.md)

## Proof depends on

- [Prime ideal theorem for distributive lattices](../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/a-prime-ideal-separates-disjoint-ideals-and-filt/prime-ideal-theorem-for-distributive-lattices.md)

## Related topics

- [Congruence-simple distributive lattices](../../../../Order/lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/lattice-congruences/congruence-simple-distributive-lattices.md)

## Sources

- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser, 2011 (not read; unverified).
