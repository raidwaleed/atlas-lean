# Roberts's theorem on unit interval graphs

Let $G$ be a finite simple graph, possibly without vertices. Call $G$ an *interval graph* if one can choose for every vertex $v$ a closed interval $I_v = [l_v, r_v]$ of real numbers with $l_v \le r_v$ such that any two different vertices $v$ and $w$ are adjacent exactly when $I_v \cap I_w \ne \emptyset$. Call $G$ a *unit interval graph* if this is possible with intervals that all have length $1$.

Then $G$ is a unit interval graph if and only if $G$ is an interval graph and is [claw-free](../../independence-and-domination/independence-polynomial-of-claw-free-graphs/is-claw-free.md), that is, no vertex of $G$ has three different neighbours that are pairwise not adjacent.

## Expansion

If three pairwise disjoint intervals of length $1$ all meet a closed interval, then this interval contains the middle one of the three and points on both sides of it, so its length is greater than $1$. Hence a unit interval graph is claw-free. Conversely, let $G$ be an interval graph without a claw, and write $v < w$ if $I_v$ lies to the left of $I_w$ and does not meet it. Let $D(v)$ be the set of all $u$ with $u < v$, and $U(v)$ the set of all $u$ with $v < u$. The sets $D(v)$ form a chain under inclusion, since $D(v)$ depends only on the left end of $I_v$; in the same way the sets $U(v)$ form a chain. If $D(v)$ were a proper subset of $D(w)$ and $U(v)$ a proper subset of $U(w)$, one could take $a \in D(w) \setminus D(v)$ and $b \in U(w) \setminus U(v)$; then $a$, $w$ and $b$ would be pairwise nonadjacent neighbours of $v$, a claw. So the vertices can be numbered $v_1, \dots, v_n$ such that $D(v_i) \subseteq D(v_j)$ and $U(v_i) \supseteq U(v_j)$ whenever $i \le j$. Then $D(v_j)$ consists of the first $p(j)$ vertices for some $p(j) < j$, and $p(1) \le \dots \le p(n)$. Now choose real numbers $t_1 < t_2 < \dots < t_n$ one after another such that, for all $i < j$, the difference $t_j - t_i$ is greater than $1$ if $i \le p(j)$ and less than $1$ if $i > p(j)$. This is possible: $t_j$ has to be greater than $t_{j-1}$ and, if $p(j) \ge 1$, than $t_{p(j)} + 1$, and, if $p(j) + 1 < j$, less than $t_{p(j)+1} + 1$; and $t_{j-1} < t_{p(j)+1} + 1$ because $p(j-1) \le p(j)$. The intervals $[t_j, t_j + 1]$ represent $G$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Roberts on indifference graphs for the theorem on unit interval graphs, compare the definitions, in particular closed or open intervals, and the statement with it and give the place.

## Depends on

- [Claw-free graph](../../independence-and-domination/independence-polynomial-of-claw-free-graphs/is-claw-free.md), for the definition

## Proof depends on

None.

## Related topics

- [Interval order](../../../Order/ordered-sets/interval-orders/interval-order.md), for the order relation of the intervals in the proof
- [Down-set characterization](../../../Order/ordered-sets/interval-orders/down-set-characterization.md), for the chains of sets $D(v)$ and $U(v)$

## Sources

- F. S. Roberts, *Indifference graphs*, in F. Harary (ed.), *Proof Techniques in Graph Theory*, Academic Press, 1969, 139–146 (not read; unverified).
