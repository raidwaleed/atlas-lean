# Toughness and vertex connectivity

Let $G$ be a finite simple graph that is connected and not complete: it has two different vertices that are not adjacent. Let $\kappa(G)$ be the least number of vertices of a set $S$ for which the graph $G - S$ that remains when $S$ is removed is disconnected, that is, has at least two connected components. Let $t(G)$ be the [toughness](toughness-and-hamiltonian-cycles.md) of $G$, the least value of $|S|$ divided by the number of components of $G - S$, over all such sets $S$. Then

$$
t(G) \le \frac{\kappa(G)}{2}.
$$

## Expansion

Take a set $S$ with $\kappa(G)$ vertices such that $G - S$ is disconnected. Then $G - S$ has at least two components, so $|S|$ divided by the number of components is at most $\kappa(G)/2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chvátal for the inequality between toughness and connectivity, compare the definitions, in particular of the connectivity, and the statement with it and give the place.

## Depends on

- [Toughness and Hamiltonian cycles](toughness-and-hamiltonian-cycles.md), for the definition of toughness

## Proof depends on

None.

## Related topics

- [Toughness of claw-free graphs](toughness-of-claw-free-graphs.md)
- [$k$-vertex-connected graph](../connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md)

## Sources

- V. Chvátal, "Tough graphs and Hamiltonian circuits", *Discrete Mathematics* 5 (1973), 215–228 (not read; unverified).
