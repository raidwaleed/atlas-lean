# Zero-dimensionality of regular P-spaces

Let $X$ be a topological space with the following two properties.

- $X$ is a *P-space*: every intersection of countably many open sets of $X$ is open.
- $X$ is *regular*: for every closed set $F \subseteq X$ and every point $x \in X \setminus F$ there are disjoint open sets $U$ and $V$ with $x \in U$ and $F \subseteq V$. Points need not be closed.

Then $X$ is zero-dimensional: for every point $x \in X$ and every open set $U$ that contains $x$ there is a set $W$, open and closed in $X$, with $x \in W \subseteq U$.

## Expansion

Put $U_0 = U$. By regularity there are open sets $U_1, U_2, \dots$ that contain $x$ such that the closure of $U_{n+1}$ is contained in $U_n$ for every $n \ge 0$. Then the intersection of all $U_n$ is also the intersection of all their closures. So it is closed, and it is open because $X$ is a P-space. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Misra and in the book of Gillman and Jerison for the base of open and closed sets of a P-space, compare the statement and the separation that is assumed with them and give the places.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Zero-dimensional space](../../../descriptive-set-theory/alexandrov-urysohn-characterization-of-baire-spa/is-zero-dimensional-space.md)

## Proof depends on

- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Sources

- A. K. Misra, *A topological view of P-spaces*, General Topology and its Applications 2 (1972), 349–362 (not read; unverified).
- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Van Nostrand, 1960 (not read; unverified).
