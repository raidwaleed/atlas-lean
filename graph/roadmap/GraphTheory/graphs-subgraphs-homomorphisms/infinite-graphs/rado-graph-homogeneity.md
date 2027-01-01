# Homogeneity of the Rado graph

A simple graph has the *extension property* if for any two disjoint finite sets $A$ and $B$ of its vertices, which may be empty, there is a vertex outside $A \cup B$ that is adjacent to every vertex in $A$ and to no vertex in $B$. Such a graph has infinitely many vertices.

The *Rado graph* has the vertices $0, 1, 2, \dots$, and two vertices $m < n$ are adjacent if and only if $2^m$ occurs when $n$ is written as a sum of different powers of $2$. It has the extension property: if $M$ is greater than all elements of $A \cup B$, the vertex $2^M + \sum_{a \in A} 2^a$ is as required.

Let $G$ and $H$ be simple graphs with countable vertex sets that have the extension property. Then every isomorphism from a finite induced subgraph of $G$ onto a finite induced subgraph of $H$ extends to an isomorphism from $G$ onto $H$.

In particular, with $G = H$ equal to the Rado graph, every isomorphism between two finite induced subgraphs of the Rado graph extends to an automorphism of the Rado graph; and, starting from the empty subgraphs, every simple graph with a countable vertex set and the extension property is isomorphic to the Rado graph.

## Expansion

List the vertices of $G$ and the vertices of $H$ as sequences. Let $f$ be an isomorphism from the subgraph of $G$ induced on a finite set $S$ onto the subgraph of $H$ induced on $f(S)$. Let $x$ be the first vertex of $G$ that is not in $S$. By the extension property of $H$ there is a vertex $y$ outside $f(S)$ that is adjacent to $f(s)$ for every $s \in S$ that is adjacent to $x$, and not adjacent to $f(s)$ for the other $s \in S$; take the first such vertex in the list. Then $f$ together with $x \mapsto y$ is again an isomorphism between finite induced subgraphs. In the next step do the same with the first vertex of $H$ that is not yet an image, using the extension property of $G$. Repeat the two steps in turn. Every vertex of $G$ and every vertex of $H$ is reached after finitely many steps, so the union of these maps is an isomorphism from $G$ onto $H$. As the first suitable vertex is taken each time, no axiom of choice is needed. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Cameron on the random graph for the characterisation by the extension property and for the homogeneity, and in the article of Rado for the construction on the natural numbers, compare the statement with them and give the places.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Rado, *Universal graphs and universal functions*, Acta Arithmetica 9 (1964), 331–340 (not read; unverified).
- P. J. Cameron, *The random graph*, in R. L. Graham and J. Nešetřil (eds.), *The Mathematics of Paul Erdős II*, Springer, 1997, 333–351 (not read; unverified).
