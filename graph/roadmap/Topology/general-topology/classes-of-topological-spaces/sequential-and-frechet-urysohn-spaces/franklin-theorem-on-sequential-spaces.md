# Franklin's theorem on sequential spaces and metrisable spaces

Let $X$ be a topological space; no separation axiom is assumed. A sequence $(x_n)_{n \in \mathbb{N}}$ in $X$ *converges* to $x \in X$ if every open set that contains $x$ contains $x_n$ for all but finitely many $n$; a sequence can converge to several points. A subset $U \subseteq X$ is *sequentially open* if for every $x \in U$ and every sequence in $X$ that converges to $x$, all but finitely many terms of the sequence lie in $U$. Every open set is sequentially open. The space $X$ is *sequential* if every sequentially open subset of $X$ is open.

Then $X$ is sequential if and only if there are a metrisable space $M$ and a quotient map $M \to X$.

## Expansion

In a metrisable space every sequentially open set is open, because a point has a countable base of neighbourhoods. If $q : M \to X$ is a quotient map and $U$ is sequentially open in $X$, then $q^{-1}(U)$ is sequentially open in $M$, since $q$ is continuous, and so $U$ is open when $M$ is metrisable. Conversely, let $X$ be sequential. For every pair of a sequence in $X$ and a point to which it converges take a copy of the space of the points $1, \tfrac12, \tfrac13, \dots$ and $0$ of the real line. Let $M$ be the disjoint union of these copies, which is metrisable, and map the points $1, \tfrac12, \tfrac13, \dots$ of a copy to the terms of its sequence and the point $0$ to the chosen limit. This map is continuous, it is surjective because of the constant sequences, and a set with an open preimage is sequentially open. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the first article of Franklin for the characterisation of sequential spaces as quotients of metric spaces, compare the statement and the separation that is assumed with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Separation by a finite real distance](../../../metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md), for metric spaces
- [Quotient map](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md)

## Proof depends on

- [Continuity out of a disjoint union](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuity-out-of-a-disjoint-union.md)

## Sources

- S. P. Franklin, *Spaces in which sequences suffice*, Fundamenta Mathematicae 57 (1965), 107–115 (not read; unverified).
- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
