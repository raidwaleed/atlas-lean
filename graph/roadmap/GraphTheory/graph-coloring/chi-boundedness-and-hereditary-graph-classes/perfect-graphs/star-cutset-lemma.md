# Chvátal's star cutset lemma

A finite simple graph $G$ is *minimally imperfect* if it is not [perfect](is-perfect.md) but every induced subgraph of $G$ with fewer vertices is perfect. A *star cutset* of $G$ is a nonempty set $C$ of vertices of $G$ with two properties. The graph $G - C$ that remains when $C$ is removed is disconnected, that is, its vertices can be divided into two nonempty sets without edges between them. And some vertex $w \in C$ is adjacent to all other vertices of $C$.

No minimally imperfect graph has a star cutset.

## Expansion

Let $G$ be minimally imperfect with clique number $\omega$; then $G$ has no proper colouring with $\omega$ colours. Suppose that $C$ is a star cutset with the vertex $w$ as in the definition, and that $A$ and $B$ are nonempty sets without edges between them into which the vertices of $G - C$ are divided. The induced subgraphs $G_1$ on $A \cup C$ and $G_2$ on $B \cup C$ are perfect, so each has a proper colouring with $\omega$ colours. Let $S_1$ and $S_2$ be the sets of the vertices that have the colour of $w$ in these two colourings. The vertex $w$ is the only vertex of $C$ in $S_1$ or in $S_2$, so no two vertices of $S = S_1 \cup S_2$ are adjacent. Every clique of $G - S$ lies in $G_1 - S_1$ or in $G_2 - S_2$, and these graphs have proper colourings with $\omega - 1$ colours. So the clique number of $G - S$ is at most $\omega - 1$. As $G - S$ is perfect, it has a proper colouring with $\omega - 1$ colours, and one more colour for $S$ gives a proper colouring of $G$ with $\omega$ colours, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chvátal for the theorem on star-cutsets in minimal imperfect graphs, compare the definition of a star-cutset and the statement with it and give the place.

## Depends on

- [Perfect graph](is-perfect.md)

## Proof depends on

None.

## Sources

- V. Chvátal, "Star-cutsets and perfect graphs", *Journal of Combinatorial Theory, Series B* 39 (1985), 189–199 (not read; unverified).
