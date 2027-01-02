# The Havel–Hakimi algorithm

Let $V$ be a finite set, which may be empty, and let $d(v) \ge 0$ be an integer for every $v \in V$. The following algorithm decides whether there is a simple graph on $V$ in which every vertex $v$ has [degree](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md) $d(v)$. It keeps a function $e$ from $V$ to the integers $\ge 0$, which is $d$ at the start, and a list of pairs of elements of $V$, which is empty at the start. As long as $e$ is not zero everywhere, it does the following *round*:

1. Choose $x \in V$ for which $e(x)$ is largest.
2. If there are fewer than $e(x)$ elements $v \ne x$ of $V$ with $e(v) > 0$, stop with the answer no.
3. Otherwise choose a set $T \subseteq V \setminus \{x\}$ with exactly $e(x)$ elements such that $e(t) \ge e(u)$ for all $t \in T$ and all $u \in V \setminus (T \cup \{x\})$. Add the pairs $\{x, t\}$ with $t \in T$ to the list, replace $e(t)$ by $e(t) - 1$ for every $t \in T$, and then replace $e(x)$ by $0$.

When $e$ is zero everywhere, it stops with the answer yes.

For every choice of $x$ and $T$ in the rounds, the algorithm stops after at most $|V|$ rounds. The answer is yes if and only if there is a simple graph on $V$ in which every vertex $v$ has degree $d(v)$. If the answer is yes, the pairs in the list are the edges of such a graph.

## Expansion

In step 3 all elements $t$ of $T$ have $e(t) > 0$, so $e$ never becomes negative, and a value that is $0$ stays $0$. In each round that does not stop with the answer no, $e(x)$ changes from a positive value to $0$; this bounds the number of rounds, and it shows that no pair enters the list twice. After each round $d(v) - e(v)$ is the number of pairs in the list that contain $v$, so the list is correct if the answer is yes. If a simple graph on $V$ has the degrees $e$, then $x$ has $e(x)$ neighbours, all with positive degree, so the algorithm does not stop in step 2. By the star-constrained Havel–Hakimi theorem, without forbidden edges and for the vertices $v$ with $e(v) > 0$, there is then also a graph for the new values of $e$. So the answer is yes if there is a graph for $d$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Havel and Hakimi for the reduction of a degree sequence at a vertex of largest degree, compare the algorithm and the statement with them and give the place.

## Depends on

- [Degree at a vertex with finitely many neighbors](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md)

## Proof depends on

- [Star-constrained Havel–Hakimi theorem](../star-degree-reduction/star-constrained-havel-hakimi.md)

## Related topics

- [Erdős–Gallai theorem](../erdos-gallai.md)

## Sources

- V. Havel, "Poznámka o existenci konečných grafů", *Časopis pro pěstování matematiky* 80 (1955), 477–480 (not read; unverified).
- S. L. Hakimi, "On realizability of a set of integers as degrees of the vertices of a linear graph. I", *Journal of the Society for Industrial and Applied Mathematics* 10 (1962), 496–506 (not read; unverified).
