# Roberts's bound on the boxicity of a finite graph

Let $G$ be a finite simple graph with $n \ge 0$ vertices. For an integer $d \ge 1$ a *box* in $\mathbb{R}^d$ is a product of $d$ closed bounded intervals $[a, b]$ with $a \le b$. The *boxicity* of $G$ is $0$ if any two different vertices of $G$ are adjacent. Otherwise it is the least integer $d \ge 1$ for which one can choose a box in $\mathbb{R}^d$ for every vertex such that any two different vertices are adjacent exactly when their boxes intersect.

Such an integer $d$ always exists, and the boxicity of $G$ is at most $\lfloor n/2 \rfloor$. If $n = 2k$ with $k \ge 1$, and if $G$ arises from a complete graph with $n$ vertices by deleting the edges of a perfect matching, then the boxicity of $G$ is $k$.

## Expansion

Two boxes intersect if and only if their intervals intersect in every coordinate. For the upper bound use induction on $n$. If $G$ is not complete, let $u$ and $v$ be two different vertices that are not adjacent. Take boxes for the graph without $u$ and $v$ if this graph is not complete, and give $u$ and $v$ in all these coordinates an interval that meets all other intervals. Add one more coordinate, in which $u$ has the interval $[0, 0]$ and $v$ the interval $[1, 1]$. In it another vertex has the interval $[0, 1]$ if it is adjacent to both $u$ and $v$, the interval $[0, \frac12]$ if it is adjacent to $u$ only, the interval $[\frac12, 1]$ if it is adjacent to $v$ only, and the interval $[\frac12, \frac12]$ if it is adjacent to neither. So the boxicity grows by at most $1$ when these two nonadjacent vertices are added back. For the lower bound let $a, a'$ and $b, b'$ be two different pairs of the matching. They cannot both be separated in the same coordinate: if the intervals of $a$ and $a'$ are disjoint, the intervals of $b$ and $b'$ meet both of them and so both contain the gap between them. Hence each of the $k$ pairs needs a coordinate of its own. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Roberts on boxicity and cubicity for the upper bound and for the graph that attains it, compare the definition of the boxicity of a complete graph and the statement with it and give the places.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Feasible instances of BOXICITY AT MOST 2](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/boxicity/boxicity-two-feasible.md), for the definition in the case of boxicity at most two

## Sources

- F. S. Roberts, *On the boxicity and cubicity of a graph*, in W. T. Tutte (ed.), *Recent Progress in Combinatorics*, Academic Press, 1969, 301–310 (not read; unverified).
