# Zone abstract transformers and shortest-path closure

Let $\mathbb{I} \in \{\mathbb{Z}, \mathbb{Q}, \mathbb{R}\}$, let $V = \{v_1, \dots, v_N\}$ be $N \ge 0$ program variables, and adjoin a distinguished zero variable $v_0$ pinned to $0$ so that unary bounds $v_j \le c$ and $-v_i \le c$ become difference constraints $v_j - v_0 \le c$ and $v_0 - v_i \le c$. Represent a zone by an $(N+1) \times (N+1)$ [difference-bound matrix](../../static-analysis/sound-optimal-and-complete-abstractions/difference-bound-matrices-and-octagons.md) $m$ over $\mathbb{I} \cup \{+\infty\}$, with rows and columns $0, \dots, N$, whose concretization is $Z(m) = \{(s_1, \dots, s_N) \in \mathbb{I}^N \mid (0, s_1, \dots, s_N) \in D(m)\}$, where $D(m)$ is the domain of $m$. Put $Z(\bot) = \emptyset$, and $s_0 = 0$ for every $s \in \mathbb{I}^N$.

The *closure* $m^*$ of $m$ is computed by the pivots of the [Floyd–Warshall algorithm](../../../graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-spec.md): for $h = 0, 1, \dots, N$ in this order, replace every entry $m_{ij}$, the diagonal included, by $\min(m_{ij}, m_{ih} + m_{hj})$, computed from the matrix before this step. If the result has a strictly negative diagonal entry, then $m^* = \bot$; otherwise $m^*$ is the result with every diagonal entry replaced by $0$. The matrix $m$ is *closed* if $m^* = m$.

For a matrix $m$ as above and a constant $c \in \mathbb{I}$, define the four zone transformers; entries that are not mentioned keep their value.

1. **Variable forget ($v_k := *$, $1 \le k \le N$):** set $m'_{k j} = m'_{i k} = +\infty$ for all $i, j \neq k$ and $m'_{k k} = 0$.
2. **Invertible translation ($v_k := v_k + c$, $1 \le k \le N$):** set $m'_{k j} = m_{k j} - c$ ($j \neq k$) and $m'_{i k} = m_{i k} + c$ ($i \neq k$), where $+\infty$ stays $+\infty$.
3. **Copy-offset ($v_k := v_\ell + c$, $1 \le k \le N$, $0 \le \ell \le N$, $\ell \neq k$, which is $v_k := c$ for $\ell = 0$):** forget $v_k$, set $m'_{\ell k} = c$ and $m'_{k \ell} = -c$, and take the closure.
4. **Difference guard ($v_j - v_i \le c$, $0 \le i, j \le N$):** replace $m_{i j}$ by $\min(m_{i j}, c)$ and take the closure.

Write $m'$ for the final result, after the closure in cases 3 and 4, which can be $\bot$ in these two cases, and $s[v_k \mapsto t]$ for $s$ with its $k$-th coordinate replaced by $t$.

**Soundness.** For every matrix $m$ as above:

1. Variable forget: $Z(m')$ contains $s[v_k \mapsto t]$ for all $s \in Z(m)$ and $t \in \mathbb{I}$.
2. Invertible translation: $Z(m')$ contains $s[v_k \mapsto s_k + c]$ for all $s \in Z(m)$.
3. Copy-offset: $Z(m')$ contains $s[v_k \mapsto s_\ell + c]$ for all $s \in Z(m)$.
4. Difference guard: $Z(m')$ contains every $s \in Z(m)$ with $s_j - s_i \le c$.

**Exactness.** If moreover $Z(m) \neq \emptyset$ and $m$ is closed:

1. Variable forget: $m'$ is closed and $Z(m') = \{s[v_k \mapsto t] \mid s \in Z(m),\; t \in \mathbb{I}\}$.
2. Invertible translation: $m'$ is closed and $Z(m') = \{s[v_k \mapsto s_k + c] \mid s \in Z(m)\}$.
3. Copy-offset: $Z(m') = \{s[v_k \mapsto s_\ell + c] \mid s \in Z(m)\}$.
4. Difference guard: $Z(m') = \{s \in Z(m) \mid s_j - s_i \le c\}$, and $m' = \bot$ if and only if this set is empty.

The closure of $m$ is computed in $O(N^3)$ time as $N \to \infty$, if each entry computed in a pivot step and each test of a diagonal entry counts as one unit of time: there are $N + 1$ pivot steps with $(N+1)^2$ entries each, and $N + 1$ diagonal entries. See [Floyd–Warshall performs $n^2 + n^3$ steps](../../../graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-time.md) for the algorithm with integer weights. This is not part of the formal statement.

If $Z(m) \neq \emptyset$ and $m$ is closed, each of the four transformers is also optimal: among $\bot$ and all $(N+1) \times (N+1)$ difference-bound matrices over $\mathbb{I} \cup \{+\infty\}$, ordered entry by entry with $\bot$ least, $m'$ is the least one whose zone contains the set on the right-hand side of the equality for $Z(m')$. This is not part of the formal statement.

See [Shortest-path closure is a normal form for difference-bound matrices](../../static-analysis/sound-optimal-and-complete-abstractions/shortest-path-closure-is-a-normal-form-for-differ.md) for the closure of a matrix with nonempty domain.

## Proof sketch

The proof uses [Domain of a difference-bound matrix](../dbm-domain.md), [Shortest-path closure is a normal form for difference-bound matrices](../../static-analysis/sound-optimal-and-complete-abstractions/shortest-path-closure-is-a-normal-form-for-differ.md) and [Floyd–Warshall computes shortest-path distances](../../../graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-spec.md).

## Sources

- A. Miné, "A new numerical abstract domain based on difference-bound matrices", *PADO 2001*, LNCS 2053, Springer, 2001, pp. 155–172, Sections 3–4, <https://doi.org/10.1007/3-540-44978-7_10>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.4, <https://doi.org/10.1561/2500000034>
