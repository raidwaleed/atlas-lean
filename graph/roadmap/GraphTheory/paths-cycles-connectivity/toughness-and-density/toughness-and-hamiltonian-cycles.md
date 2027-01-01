# Toughness and Hamiltonian cycles

Let $G$ be a finite simple graph with vertex set $V \ne \emptyset$. For $S \subseteq V$ let $c(G - S)$ be the number of connected components of the graph that remains when the vertices in $S$ are removed; it is $0$ for $S = V$. The *toughness* of $G$ is

$$
t(G) = \min \Bigl\{ \frac{|S|}{c(G - S)} : S \subseteq V,\ c(G - S) \ge 2 \Bigr\},
$$

and $t(G) = \infty$ if there is no such set $S$, which is the case exactly when any two different vertices of $G$ are adjacent.

If $G$ is Hamiltonian, that is, if $G$ has a cycle that visits every vertex exactly once, then $t(G) \ge 1$. In particular, $c(G - S) \le |S|$ for every nonempty set $S \subseteq V$.

## Expansion

Let $C$ be a cycle of $G$ that visits every vertex exactly once, and let $S$ be a nonempty set of vertices. When the vertices in $S$ are removed from $C$, at most $|S|$ paths remain, because each of them is followed on $C$ by a vertex of $S$, and different paths by different vertices. These paths contain all vertices of $G - S$, and each of them lies in one component of $G - S$. So $G - S$ has at most $|S|$ components. For $S = \emptyset$ there is one component, so this set does not occur in the definition of $t(G)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chvátal for the definition of toughness and the remark that Hamiltonian graphs are 1-tough, compare the definition, in particular for complete graphs, with the statement and give the place.

## Depends on

- [Cycles in a graph](../cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md)
- [Graph with a Hamiltonian cycle](../hamiltonian-cycles/has-hamiltonian-cycle.md)

## Proof depends on

None.

## Related topics

- [Dirac's theorem](../hamiltonian-cycles/dirac.md)

## Sources

- V. Chvátal, "Tough graphs and Hamiltonian circuits", *Discrete Mathematics* 5 (1973), 215–228 (not read; unverified).
