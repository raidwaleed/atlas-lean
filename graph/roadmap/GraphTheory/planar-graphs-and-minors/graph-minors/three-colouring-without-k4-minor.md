# Three-colourings of finite graphs without a $K_4$ minor

Let $G$ be a finite simple graph that does not have the complete graph $K_4$ as a [minor](finite-graph-minors-iff-branch-set-models.md): there are no four nonempty, pairwise disjoint sets of vertices of $G$ that induce connected subgraphs and such that, between any two of them, there is an edge of $G$. Then $G$ has a proper vertex colouring with three colours.

## Expansion

Let $W$ be a nonempty set of vertices of $G$. If every vertex of the induced subgraph $G[W]$ had degree at least $3$ in $G[W]$, this subgraph would contain a subdivision of $K_4$ by Dirac's theorem. Each inner vertex of the six paths can then be put into the set of one of the two ends of its path, so that four disjoint connected sets arise with an edge between any two of them; this contradicts the assumption on $G$. So $G[W]$ has a vertex of degree at most $2$. Hence $G$ is $2$-degenerate, and a $2$-degenerate graph has a proper colouring with three colours. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Hadwiger for the case of four vertices of his conjecture, compare the statement on graphs without a $K_4$ minor with it and give the place.

## Depends on

- [Finite graph minors are exactly the graphs with branch-set models](finite-graph-minors-iff-branch-set-models.md)
- [Finite simple graph](fin-graph.md)
- [Complete graph as a finite graph](clique-fin-graph.md)
- [A coloring as a homomorphism to a complete graph](../../graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md), for proper vertex colourings

## Proof depends on

- [Dirac's theorem on subdivisions of $K_4$](dirac-subdivision-of-k4.md)
- [Degenerate graph](../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)
- [$k$-degenerate graphs are $(k + 1)$-colorable](../../graph-coloring/part-01/degeneracy-and-greedy-coloring/colorable.md)

## Sources

- H. Hadwiger, "Über eine Klassifikation der Streckenkomplexe", *Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich* 88 (1943), 133–142 (not read; unverified).
- G. A. Dirac, "A property of 4-chromatic graphs and some remarks on critical graphs", *Journal of the London Mathematical Society* 27 (1952), 85–92 (not read; unverified).
