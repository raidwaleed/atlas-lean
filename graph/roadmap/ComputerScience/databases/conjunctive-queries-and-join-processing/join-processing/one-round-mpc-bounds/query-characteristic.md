# Query characteristic

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a full, self-join-free [conjunctive query](../../conjunctive-queries/query.md) with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and atom arities $r_1, \dots, r_\ell \ge 1$, where each $\bar{x}_j$ is an $r_j$-tuple of variables from $\{x_1, \dots, x_k\}$ and every variable $x_i$ occurs in at least one atom. Let $r = \sum_{j=1}^\ell r_j$ be the sum of the arities of all atoms.

The query hypergraph of $q$ has [vertex set](../hypergraph-vertices.md) $\{x_1, \dots, x_k\}$ and one [hyperedge](../hypergraph-edges.md) $\mathrm{vars}(S_j) \subseteq \{x_1, \dots, x_k\}$ for each atom $S_j$ ($j \in \{1, \dots, \ell\}$). Two distinct variables are adjacent when some atom contains both of them. The **connected components** of $q$ are the connected components of its query hypergraph, and $q$ is **connected** when it has a single connected component ($c = 1$).

The **characteristic** of $q$ (in the sign convention of Beame, Koutris and Suciu, PODS 2013) is the integer

$$
\chi(q) = k + \ell - r - c,
$$

where $c \ge 1$ is the number of connected components of $q$. For a connected query, $\chi(q) = k + \ell - r - 1$.

The same formula defines $\chi(q)$ for every conjunctive query, in which self-joins, constants and variables outside the head are allowed. Then $k$ is the number of distinct variables of the head and the body, $\ell$ is the number of listed atoms, repetitions included, $r$ counts all argument positions of the atoms, those with constants included, and $c$ is the number of connected components, which is $0$ for a query without variables.

## Remarks

For $q$ as at the start of this page, the connected components correspond to the maximal connected subqueries of $q$: the atoms whose variables lie in one component form such a subquery. This is not part of the formal statement.

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §2.3, p. 4](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=4).
