# Countable tightness and sequential spaces

Let $X$ be a sequential space: a subset $U \subseteq X$ is open whenever every sequence in $X$ that converges to a point of $U$ has all but finitely many of its terms in $U$. No separation axiom is assumed.

Then $X$ is countably tight: for every subset $A \subseteq X$ and every point $x$ in the closure of $A$ there is a subset $B \subseteq A$, finite or countably infinite, such that $x$ is in the closure of $B$.

## Expansion

Let $A^*$ be the union of the closures of all countable subsets of $A$. It contains $A$ and is contained in the closure of $A$. If a sequence of points of $A^*$ converges to a point $x$, choose for each term a countable subset of $A$ whose closure contains it. The union of these sets is a countable subset of $A$, and its closure contains all terms of the sequence and so also $x$. Hence $A^*$ contains the limits of its convergent sequences. In a sequential space such a set is closed, so $A^*$ is the closure of $A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Engelking for the tightness of sequential spaces, compare the statement with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Closed set](../../../topological-spaces/open-and-closed-sets/closed-set.md)

## Sources

- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
