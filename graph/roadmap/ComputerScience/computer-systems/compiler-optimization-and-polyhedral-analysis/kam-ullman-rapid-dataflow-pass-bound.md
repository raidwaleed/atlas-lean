# Kam–Ullman pass bound for rapid dataflow frameworks

In reverse-postorder round-robin iteration of Kildall's dataflow algorithm, a distributive dataflow framework with an admissible set of transfer functions halts within $d(G, T) + 3$ passes on every flow graph $G$ of DFST loop connectedness $d(G, T)$ if and only if its transfer functions satisfy the Kam–Ullman rapidity condition.

Let $D = (L, \wedge, F)$ be a distributive dataflow framework on a meet-semilattice $L$ with a least element $0$ (in Kam and Ullman's meet convention, dual to the join convention of [monotone frameworks](../../programming-language-semantics/static-analysis/monotone-frameworks-and-the-worklist-algorithm.md)), where $F$ is an *admissible* set of transfer functions $L \to L$. This means that every $f \in F$ is distributive, $f(x \wedge y) = f(x) \wedge f(y)$ for all $x, y \in L$; that $F$ contains the identity and is closed under composition; and that for every $x \in L$ there is an $f \in F$ with $x \le f(0)$. No chain condition on $L$ is assumed. In particular, $L$ need not be *bounded* (meaning for every $x \in L$, all chains descending from $x$ have bounded length, where the bound may depend on $x$).

A *flow graph* $G = (N, E, n_0)$ is a finite directed graph with an entry $n_0$ from which every node is reachable; self-loops and edges into $n_0$ are allowed. A depth-first search of $G$ from $n_0$, which may take the out-neighbours of each node in any fixed order, gives a depth-first spanning tree (DFST) $T$ and a *reverse postorder*, which lists the nodes from the latest finished to the earliest finished. An edge $(u, v)$ is a *back edge* if $v$ is $u$ itself or an ancestor of $u$ in $T$. The *loop connectedness* $d(G, T)$ is the maximum number of DFST back edges appearing on any cycle-free path in $G$, that is, on any path with distinct nodes, wherever it starts.

Each node $n$ carries a transfer function $f_n \in F$. The iteration keeps for each node $n$ a value $x_n$, the information on entry to $n$, before $f_n$ applies. A pass visits every node once, in reverse postorder, and a visit to $n$ at once replaces $x_n$ by its meet with the values $f_p(x_p)$ of all predecessors $p$ of $n$. The iteration halts after the first pass that changes no value, and that pass is counted. The entry starts at $0$.

- In *Algorithm K*, the other nodes start without a value, and a predecessor without a value contributes nothing to a meet. The pass that computes the first values is counted.
- In *Algorithm MK*, which needs a greatest element $1$ of $L$, the other nodes start at $1$.

The [meet-over-all-paths solution](../../programming-language-semantics/static-analysis/meet-over-all-paths-versus-the-fixed-point.md) assigns to each node $n$ the greatest lower bound $a_n$ of the values $f_{n_{k-1}}(\cdots f_{n_1}(f_{n_0}(0)) \cdots)$ over all paths $n_0 \to n_1 \to \dots \to n_k = n$ from the entry. Paths may revisit nodes, and the path without edges has value $0$. The solution must also make $f_n(a_n)$ the greatest lower bound of the values $f_{n_k}(\cdots f_{n_1}(f_{n_0}(0)) \cdots)$ of the same paths after the transfer at $n$.

The framework $D$ is *rapid* (Kam–Ullman condition $(*)$) if for all $f, g \in F$ and all $x \in L$,

$$
f\bigl(g(0)\bigr) \ge g(0) \wedge f(x) \wedge x.
$$

When $L$ has a greatest element $1$, this is equivalent to condition $(**)$: $f(g(0)) \ge g(0) \wedge f(1)$ for all $f, g \in F$.

**Theorem (Kam and Ullman, 1976).** The framework $D$ satisfies condition $(*)$ if and only if, for every flow graph $G$, every DFST $T$ of $G$, and every assignment of transfer functions from $F$ to the nodes of $G$, Algorithm K halts in at most $d(G, T) + 3$ passes. In detail:

1. **Sufficiency (Theorem 2, \"if\" direction; exactness by Theorem 1).** If $D$ satisfies condition $(*)$, then for every flow graph $G$, every DFST $T$ of $G$, and every assignment of transfer functions from $F$ to nodes of $G$, Algorithm K halts in at most $d(G, T) + 3$ passes, and its final values are the exact meet-over-all-paths solution (Theorem 1). If $L$ also has a greatest element $1$, then Algorithm MK halts in at most $d(G, T) + 2$ passes (Theorem 7), and its final values are the meet-over-all-paths solution too.
2. **Necessity (Theorem 2, \"only if\" direction).** If $D$ violates condition $(*)$, then for every integer $d \ge 1$ there exists a flow-graph instance $(G, T)$ with $d(G, T) = d$ and transfer functions from $F$ on which Algorithm K requires at least $2d + 2$ passes. This is strictly more than $d(G, T) + 3$ passes when $d \ge 2$; for $d = 2$ it is at least $6$ passes.
3. **Loop connectedness zero.** If $f(f(g(0))) \ge g(0) \wedge f(g(0))$ fails for some $f, g \in F$, then there exists a flow-graph instance $(G, T)$ with $d(G, T) = 0$ and transfer functions from $F$ on which Algorithm K requires at least $4$ passes. This is a hypothesis of its own: a violation of condition $(*)$ alone is not claimed to give an instance with $d(G, T) = 0$.

The flow graphs for parts 2 and 3 are constructed here and may differ from those of Kam and Ullman; the hypothesis of part 3 is the one this construction uses.

## Remarks

The source's claims beyond the statement above. In Theorem 2 (not read; unverified), Hecht and Ullman give the same bound of $d(G, T) + 2$ passes for bit-vector problems.

## Sources

- J. B. Kam and J. D. Ullman, "Global Data Flow Analysis and Iterative Algorithms", *Journal of the ACM* 23(1):158–171, 1976, [doi:10.1145/321921.321938](https://doi.org/10.1145/321921.321938), Sections 2–5 (Theorems 1 and 2) and Section 7 (Theorem 7, Algorithm MK).
- M. S. Hecht and J. D. Ullman, "A Simple Algorithm for Global Data Flow Analysis Problems", *SIAM Journal on Computing* 4(4):519–532, 1975, [doi:10.1137/0204044](https://doi.org/10.1137/0204044), Theorem 2.
