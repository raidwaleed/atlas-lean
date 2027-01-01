# Hajós's construction of graphs of large chromatic number

Let $k \ge 1$ be an integer. All graphs here are finite and simple. Let $\mathcal{H}_k$ be the smallest class of graphs that is closed under isomorphism and has the following properties:

1. the complete graph $K_{k+1}$ belongs to $\mathcal{H}_k$;
2. if $G$ belongs to $\mathcal{H}_k$ and $x, y$ are two different vertices that are not adjacent in $G$, then the graph that arises from $G$ by identifying $x$ and $y$, with parallel edges replaced by one edge, belongs to $\mathcal{H}_k$;
3. if $G_1$ and $G_2$ belong to $\mathcal{H}_k$ and have exactly one common vertex $x$, and if $x y_1$ is an edge of $G_1$ and $x y_2$ is an edge of $G_2$, then the graph that arises from $G_1 \cup G_2$ by deleting the edges $x y_1$ and $x y_2$ and adding the edge $y_1 y_2$ belongs to $\mathcal{H}_k$.

Then a finite simple graph has no proper vertex colouring with $k$ colours if and only if it has a subgraph that belongs to $\mathcal{H}_k$. Equivalently, a finite simple graph has no proper vertex colouring with $k$ colours if and only if it arises from a graph in $\mathcal{H}_k$ by adding vertices and edges, possibly none.

## Expansion

No graph in $\mathcal{H}_k$ has a proper colouring with $k$ colours. This is clear for $K_{k+1}$. A colouring after the identification in 2 gives one before it. In a colouring of the graph in 3 the vertices $y_1$ and $y_2$ have different colours, so at least one of them has another colour than $x$, and then the corresponding graph $G_1$ or $G_2$ has a proper colouring with $k$ colours too.

Conversely, suppose that some graph on a finite vertex set has no colouring with $k$ colours and no subgraph in $\mathcal{H}_k$, and let $G$ be such a graph on this vertex set with as many edges as possible. If nonadjacency were transitive on $G$, then $G$ would be a complete multipartite graph with at least $k + 1$ parts and would contain $K_{k+1}$. So there are vertices $y_1, x, y_2$ such that $x$ is adjacent to neither $y_1$ nor $y_2$, but $y_1 y_2$ is an edge. By the choice of $G$ the graph $G$ with the additional edge $x y_i$ has a subgraph $H_i$ in $\mathcal{H}_k$, for $i = 1, 2$, and $H_i$ contains this edge. Take a copy of $H_2$ that has only the vertex $x$ in common with $H_1$, and apply 3 to $H_1$ and this copy. In the resulting graph, for each vertex $v \ne x$ that lies both in $H_1$ and in $H_2$, one after the other, identify $v$ with the vertex of the copy that corresponds to $v$. Give each vertex of the copy the name of the vertex of $G$ to which it corresponds. At every step each edge joins two vertices whose names are adjacent in $G$, so two vertices with the same name are not adjacent, and 2 applies. The final graph belongs to $\mathcal{H}_k$ and is isomorphic to a subgraph of $G$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Hajós for the operations and the theorem, compare the operations and the number of colours with the statement and give the place.

## Depends on

- [A coloring as a homomorphism to a complete graph](../proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md)

## Proof depends on

- [Transitivity of nonadjacency](../../graph-families-and-operations/complete-multipartite-graphs/transitivity-of-nonadjacency.md), for the definition of complete multipartite graphs

## Sources

- G. Hajós, "Über eine Konstruktion nicht n-färbbarer Graphen", *Wissenschaftliche Zeitschrift der Martin-Luther-Universität Halle-Wittenberg, Mathematisch-Naturwissenschaftliche Reihe* 10 (1961), 116–117 (not read; unverified).
- R. Diestel, *Graph Theory*, 5th edition, Graduate Texts in Mathematics 173, Springer, 2017 (not read; unverified).
