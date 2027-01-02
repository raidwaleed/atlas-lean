# Lovász's replication lemma

Let $G$ be a finite simple graph and let $v$ be a vertex of $G$. Let $G'$ be the graph that arises from $G$ by adding one new vertex $v'$ and joining it by edges to $v$ and to all neighbours of $v$ in $G$, and to no other vertex.

If $G$ is [perfect](is-perfect.md), then $G'$ is perfect.

## Expansion

Write $\omega$ for the clique number, and use induction on the number of vertices of $G$. An induced subgraph of $G'$ that does not contain both $v$ and $v'$ is isomorphic to an induced subgraph of $G$. One that contains both and is not $G'$ itself arises by the same operation from an induced subgraph of $G$ with fewer vertices than $G$. So it remains to show that $G'$ has a proper colouring with $\omega(G')$ colours. If $v$ lies in a clique of $G$ with $\omega(G)$ vertices, then $\omega(G') = \omega(G) + 1$, and one can colour $G$ with $\omega(G)$ colours and give $v'$ a new colour. Otherwise $\omega(G') = \omega(G)$. Take a proper colouring of $G$ with $\omega(G)$ colours, and let $K$ be the set of the vertices with the colour of $v$. Every clique of $G$ with $\omega(G)$ vertices contains a vertex of $K$, and this vertex is not $v$. So the graph that remains when $K \setminus \{v\}$ is removed from $G$ has a smaller clique number than $G$, and, as $G$ is perfect, a proper colouring with $\omega(G) - 1$ colours. No two vertices of the set $(K \setminus \{v\}) \cup \{v'\}$ are adjacent, so one more colour for this set gives a proper colouring of $G'$ with $\omega(G)$ colours. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Lovász for the lemma on the multiplication of vertices of perfect graphs, compare the statement with it and give the place.

## Depends on

- [Perfect graph](is-perfect.md)

## Proof depends on

None.

## Related topics

- [Lovász's weak perfect graph theorem](lovasz-weak-perfect-graph.md)

## Sources

- L. Lovász, "Normal hypergraphs and the perfect graph conjecture", *Discrete Mathematics* 2 (1972), 253–267 (not read; unverified).
