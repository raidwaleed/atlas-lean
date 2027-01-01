# Perfection of cographs

Let $G$ be a finite simple graph, possibly without vertices, in which no four vertices induce a path: there are no four different vertices $a, b, c, d$ such that $ab$, $bc$ and $cd$ are edges of $G$ and $ac$, $ad$ and $bd$ are not.

Then $G$ is [perfect](is-perfect.md).

## Expansion

Every induced subgraph of $G$ has the same property, so it is enough to show that the chromatic number of $G$ is equal to its clique number. Use induction on the number of vertices. The claim is clear for at most one vertex. If $G$ has at least two vertices, then $G$ or its complement is disconnected. In the first case $G$ is the disjoint union of two nonempty graphs $G_1$ and $G_2$ without edges between them, and both the chromatic number and the clique number of $G$ are the larger one of the numbers for $G_1$ and $G_2$. In the second case $G$ consists of two nonempty graphs $G_1$ and $G_2$ and all edges between them, and both the chromatic number and the clique number of $G$ are the sums of the numbers for $G_1$ and $G_2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Seinsche for the theorem on graphs without an induced path with four vertices, compare the statement with it and give the place.

## Depends on

- [Perfect graph](is-perfect.md)

## Proof depends on

- [Cograph decomposition by connectedness and complementation](../../../graph-families-and-operations/cograph-decomposition/p4-free-iff-induced-disconnected-or-comp.md)

## Sources

- D. Seinsche, "On a property of the class of n-colorable graphs", *Journal of Combinatorial Theory, Series B* 16 (1974), 191–193 (not read; unverified).
