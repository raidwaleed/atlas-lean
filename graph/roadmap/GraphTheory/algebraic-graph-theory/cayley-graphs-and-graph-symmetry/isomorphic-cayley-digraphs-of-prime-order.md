# Isomorphic Cayley digraphs of a cyclic group of prime order come from multipliers

Let $p$ be a prime number and let $S$ and $T$ be subsets of $\mathbb Z/p\mathbb Z \setminus \{0\}$. Let $X(S)$ be the [Cayley digraph](../part-01/directed-cayley-graph.md) of the additive group $\mathbb Z/p\mathbb Z$ with connection set $S$: its vertices are the elements of $\mathbb Z/p\mathbb Z$, and there is an arc from $x$ to $y$ exactly when $y - x \in S$. Define $X(T)$ in the same way.

Then $X(S)$ and $X(T)$ are isomorphic as digraphs if and only if there is an $a \in \mathbb Z/p\mathbb Z \setminus \{0\}$ with $T = aS = \{as : s \in S\}$. In particular, for $S = -S$ and $T = -T$ the same criterion decides whether the undirected Cayley graphs with these connection sets are isomorphic.

## Expansion

If $T = aS$, then $x \mapsto ax$ is an isomorphism from $X(S)$ to $X(T)$. Conversely, isomorphic digraphs have adjacency matrices with the same eigenvalues. Put $\zeta = e^{2\pi i/p}$. The eigenvalues for $S$ are the sums $\sum_{s \in S} \zeta^{js}$ with $j \in \mathbb Z/p\mathbb Z$, so $\sum_{s \in S} \zeta^{s} = \sum_{t \in T} \zeta^{jt}$ for some $j$. If $j = 0$, the right side is $|T|$, which equals $|S|$ since the numbers of arcs are equal; no $\zeta^s$ with $s \in S$ is $1$, so $S$ and $T$ are empty, and $a = 1$ will do. If $j \ne 0$, the linear independence of $\zeta, \zeta^2, \dots, \zeta^{p-1}$ over $\mathbb Q$ gives $S = jT$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Elspas and Turner's article for the isomorphism of circulant graphs with a prime number of vertices, compare the statement with it, directed graphs included, and give the place.

## Depends on

- [Cayley digraph](../part-01/directed-cayley-graph.md)

## Proof depends on

None.

## Sources

- B. Elspas and J. Turner, "Graphs with circulant adjacency matrices", *Journal of Combinatorial Theory* 9 (1970), 297–307 (not read; unverified).
