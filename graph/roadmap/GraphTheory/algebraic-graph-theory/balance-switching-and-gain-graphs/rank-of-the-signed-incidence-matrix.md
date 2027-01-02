# The rank of the incidence matrix of a signed graph

Let $G$ be a finite simple graph with vertex set $V$ and edge set $E$, let $\sigma \colon E \to \{1, -1\}$ be a function, and let $F$ be a field whose characteristic is not $2$. An *incidence matrix* of the signed graph $(G, \sigma)$ over $F$ is a matrix $H$ with rows indexed by $V$, columns indexed by $E$ and entries in $\{0, 1, -1\} \subseteq F$ such that, for every edge $e = uv$,

$$H_{u e} \ne 0, \qquad H_{v e} = - \sigma(e) \, H_{u e}, \qquad H_{w e} = 0 \quad \text{for } w \in V \setminus \{u, v\}.$$

A connected component of $G$ is *balanced* if, for every cycle of the component, the product of the values of $\sigma$ on the edges of the cycle is $1$. A component without a cycle, for example an isolated vertex, is balanced. Let $b$ be the number of balanced components of $G$. Then every incidence matrix $H$ of $(G, \sigma)$ over $F$ has rank

$$\operatorname{rank} H = |V| - b.$$

## Expansion

A row vector $y \in F^V$ satisfies $y H = 0$ if and only if $y_u = \sigma(uv) \, y_v$ for every edge $uv$. So on a component the value at one vertex determines $y$. If the component is balanced, Harary's theorem gives a function $\zeta$ on its vertices with values in $\{1, -1\}$ and $\sigma(uv) = \zeta(u) \zeta(v)$ on its edges, and the solutions on the component are the multiples of $\zeta$. If the component contains a cycle with the product $-1$, going once round the cycle gives $y_u = - y_u$ for a vertex $u$ of the cycle, so $y_u = 0$ because $2 \ne 0$ in $F$, and $y$ vanishes on the component. Therefore the space of all $y$ with $y H = 0$ has dimension $b$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Zaslavsky for the rank of the incidence matrix of a signed graph, compare the statement and the assumption on the characteristic with it and give the place.

## Depends on

- [Rank of a matrix](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Harary's balance theorem](../../social-networks/balance-of-signed-graphs/exists-side-iff-forall-is-cycle-even.md)

## Related topics

- [Rank of the oriented incidence matrix](../spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/rank-oriented-incidence.md)

## Sources

- T. Zaslavsky, "Signed graphs", *Discrete Applied Mathematics* 4 (1982), 47–74 (not read; unverified).
