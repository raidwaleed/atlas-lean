# Ore's bound for the domination number

Let $G$ be a finite simple graph with $n$ vertices in which every vertex has at least one neighbour. The graph need not be connected, and $n = 0$ is allowed. A set $D$ of vertices is [dominating](is-dominating.md) if every vertex lies in $D$ or has a neighbour in $D$, and the [domination number](domination-number.md) $\gamma(G)$ is the smallest number of elements of a dominating set. Then

$$\gamma(G) \le \frac{n}{2}.$$

## Expansion

Let $D$ be a dominating set such that no proper subset of $D$ is dominating. Each $v \in D$ has a neighbour outside $D$: otherwise all neighbours of $v$ lie in $D$, there is at least one of them, and $D \setminus \{v\}$ would be dominating. So the complement of $D$ is a dominating set too. One of the two sets has at most $n/2$ elements. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ore's book for the bound on the size of a smallest dominating set in a graph without isolated vertices, compare the statement with it and give the place.

## Depends on

- [Dominating set](is-dominating.md)
- [Domination number](domination-number.md)

## Proof depends on

None.

## Related topics

- [Domination bound](../exists-dominating-card-le.md)

## Sources

- O. Ore, *Theory of Graphs*, American Mathematical Society Colloquium Publications 38, 1962 (not read; unverified).
