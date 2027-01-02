# The ortholattice of closed sets of an orthogonality relation

An *ortholattice* is a bounded lattice $L$ with a map $x \mapsto x'$ from $L$ to $L$ such that $x'' = x$ and $x \wedge x' = 0$ for all $x \in L$, and such that $x \le y$ implies $y' \le x'$. An order-reversing involution exchanges upper and lower bounds, hence joins and meets, and $0$ and $1$. So also $x \vee x' = 1$ for all $x \in L$.

Let $X$ be a set, which may be empty, and let $\perp$ be a relation on $X$ that is symmetric and irreflexive: $x \perp y$ implies $y \perp x$, and $x \perp x$ holds for no $x \in X$. For $A \subseteq X$ put

$$
A^\perp = \{ x \in X : x \perp a \text{ for all } a \in A \},
$$

and call $A$ closed if $A = (A^\perp)^\perp$.

Then the set of the closed subsets of $X$, ordered by inclusion, is a [complete lattice](../../complete-lattices-and-infinite-joins/complete-lattice.md), and with the map $A \mapsto A^\perp$ it is an ortholattice. Its least element is $\emptyset$ and its greatest element is $X$. The infimum of a family of closed sets is its intersection, where the intersection of the empty family is $X$, and the supremum is $(U^\perp)^\perp$, where $U$ is the union of the family.

## Expansion

Since $\perp$ is symmetric, $A \subseteq B^\perp$ holds if and only if $B \subseteq A^\perp$. So $A \mapsto A^\perp$ reverses inclusions, $A \subseteq A^{\perp\perp}$, and $A^{\perp\perp\perp} = A^\perp$. In particular the closed sets are exactly the sets of the form $A^\perp$. The intersection of a family of sets $A_i^\perp$ is $\bigl( \bigcup_i A_i \bigr)^\perp$, so it is closed. So each family of closed sets has its intersection as infimum, and the least closed set that contains all members of the family is $(U^\perp)^\perp$. Since no element of $X$ is orthogonal to itself, $A \cap A^\perp = \emptyset$ for every $A \subseteq X$. One has $\emptyset^\perp = X$, and $X^\perp = X \cap X^\perp = \emptyset$, so $\emptyset$ and $X$ are closed. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Birkhoff's book for polarities and the ortholattice of an orthogonality relation, compare the assumptions on the relation and the statement with it and give the place.

## Depends on

- [A finitely presented modular ortholattice with unsolvable word problem](../../ideals-galois-connections-and-modular-lattices/decision-problems-for-modular-lattices/word-problem-for-modular-ortholattices.md), for the definition of an ortholattice
- [Bounded lattice: a lattice with a least element 0 and a greatest element 1](../../bounded-lattice.md)
- [Complete lattice](../../complete-lattices-and-infinite-joins/complete-lattice.md)
- [An irreflexive symmetric relation](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md), for the relation $\perp$

## Proof depends on

- [The Galois connection induced by a relation](../../ideals-galois-connections-and-modular-lattices/the-galois-connection-induced-by-a-relation/the-galois-connection-induced-by-a-relation.md), for the first equivalence

## Related topics

- [Formal concepts of a relation](../../ideals-galois-connections-and-modular-lattices/formal-concepts-of-a-relation/formal-concepts-of-a-relation.md)

## Sources

- G. Birkhoff, *Lattice Theory*, 3rd ed., American Mathematical Society Colloquium Publications 25, 1967 (not read; unverified).
- G. Kalmbach, *Orthomodular Lattices*, London Mathematical Society Monographs 18, Academic Press, 1983 (not read; unverified).
