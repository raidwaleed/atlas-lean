# Richardson's theorem on kernels of finite digraphs

Let $D$ be a digraph with a finite vertex set $V$, possibly empty, given by a set of arcs $u \to v$ with $u, v \in V$; loops $v \to v$ and pairs of opposite arcs are allowed. A [directed cycle](erd-s-p-sa-property-for-directed-cycles/is-directed-cycle.md) of length $m \ge 1$ consists of $m$ different vertices $v_1, \dots, v_m$ with the arcs $v_1 \to v_2, \dots, v_{m-1} \to v_m$ and $v_m \to v_1$; for $m = 1$ it is a loop. A *kernel* of $D$ is a set $K \subseteq V$ such that there is no arc $u \to v$ with $u, v \in K$, and such that for every $u \in V \setminus K$ there is an arc $u \to v$ with $v \in K$.

If $D$ has no directed cycle of odd length, then $D$ has a kernel.

## Expansion

Use induction on the number of vertices; the empty set is a kernel of the empty digraph. Let $V$ be nonempty, and let $C$ be the vertex set of a strongly connected component of $D$ that no arc leaves. Since $D$ has no odd directed cycle, every closed directed walk has even length. Choose $r \in C$, and let $S$ be the set of the vertices of $C$ that can be reached from $r$ by a directed walk of even length. All directed walks from $r$ to a given vertex of $C$ have lengths of the same parity, because each of them can be completed to a closed walk by the same walk back to $r$. So every arc between vertices of $C$ has exactly one end in $S$. Hence no arc joins two vertices of $S$. By strong connectivity every vertex of $C \setminus S$ has an arc to a vertex of $C$, and this vertex is in $S$. Remove from $D$ the set $S$ and all vertices that have an arc to a vertex of $S$. By induction the remaining digraph has a kernel $K'$. No arc goes from $K'$ to $S$, and no arc goes from $S$ to $K'$, because no arc leaves $C$ and all vertices of $C$ have been removed. So $S \cup K'$ is a kernel of $D$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Richardson for the theorem on solutions of relations without odd cycles, compare the statement, in particular the direction of the arcs in the definition of a solution and the finite case, with it and give the place.

## Depends on

- [Feasible instances of KERNEL](../../TheoryOfComputation/np-completeness/graph-covering-and-domination/domination-identifying-codes-and-metric-dimension/kernels-of-directed-graphs/kernel-feasible.md), for the definition of a kernel
- [Directed cycle of a digraph](erd-s-p-sa-property-for-directed-cycles/is-directed-cycle.md), for positive length

## Proof depends on

- [Is Strongly Connected](../matchings-and-flows/network-flows/t-joins-dijoins-and-network-flows/is-strongly-connected.md)

## Sources

- M. Richardson, "Solutions of irreflexive relations", *Annals of Mathematics* (2) 58 (1953), 573–590 (not read; unverified).
