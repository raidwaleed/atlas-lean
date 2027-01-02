# Countability of chains in free lattices

Let $F$ be a [free lattice](../../../../Logic/model-theory/undecidable-theories/theories-of-lattices/free-lattices.md) on a nonempty set $X$ of generators, which may be uncountable. Then every chain in $F$, that is, every subset of $F$ any two elements of which are comparable, is countable: finite or countably infinite.

## Expansion

There are only countably many lattice terms over a countable set of variables. So $F$ is countable if $X$ is countable. Let $X$ be uncountable, and let $G$ be the group of all permutations of $X$ that move only finitely many elements. Every $\pi \in G$ extends to an automorphism of the lattice $F$, and $G$ acts on $F$ in this way. Suppose that $u \le v$ in $F$ and $v = \pi u$ with $\pi \in G$. Then $u \le \pi u \le \pi^2 u \le \dots \le \pi^n u = u$, where $n \ge 1$ is the order of $\pi$, which is finite; so $u = v$. Hence a chain contains at most one element of each orbit of $G$. It remains to see that there are only countably many orbits. Let $X_0 \subseteq X$ be countably infinite. An element $u$ of $F$ is the value of a term in which only finitely many variables occur, and some $\pi \in G$ maps all of them into $X_0$. So every orbit contains the value of a term over $X_0$, and there are countably many such terms. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Galvin and Jónsson and in the book of Freese, Ježek and Nation for chains in free lattices, compare the statement with them and give the places.

## Depends on

- [Free lattices](../../../../Logic/model-theory/undecidable-theories/theories-of-lattices/free-lattices.md), for the lattice $F$
- [Definition of countable types](../../../../SetTheory/sets-functions-relations/countable-types/definition-of-countable-types.md), for countable sets
- [Chain height of a subset](../../../intervals-and-graded-orders/successors-covers-and-graded-orders/chain-height-of-a-subset/chain-height-of-a-subset.md), for the definition of a chain

## Proof depends on

- [Term](../../../../Logic/model-theory/undecidable-theories/term.md), for lattice terms
- [Of Term](../../../../Logic/model-theory/undecidable-theories/of-term.md), for the values of terms in $F$
- [Lattice homomorphisms](../../lattices-sublattices-and-lattice-homomorphisms/lattice-homomorphisms/lattice-homomorphisms.md), for lattice homomorphisms; the extensions of $\pi$ and $\pi^{-1}$ are inverse by freeness
- [Group](../../../../GroupTheory/group-basics/group.md), for the group $G$ of permutations
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md), for the action of $G$ on $F$
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md), for the orbits of $G$
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), for the order of $\pi$
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md), for the ambient permutation group
- [The orbits of a group action partition the set acted on](../../../../GroupTheory/permutation-groups/group-actions/orbits-partition.md), for the partition into orbits

## Sources

- F. Galvin and B. Jónsson, *Distributive sublattices of a free lattice*, Canadian Journal of Mathematics 13 (1961), 265–272 (not read; unverified).
- R. Freese, J. Ježek and J. B. Nation, *Free Lattices*, Mathematical Surveys and Monographs 42, American Mathematical Society, 1995 (not read; unverified).
