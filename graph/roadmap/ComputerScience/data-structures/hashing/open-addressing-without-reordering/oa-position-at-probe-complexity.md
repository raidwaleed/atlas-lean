# Position of a stored key and its probe complexity

Let $\mathcal{A}$ be an [insertion algorithm](oa-insertion-algorithm.md) for $n$ slots and a set $K$ of keys, let $h$ assign to each key $x \in K$ a probe sequence $h(x) = (h_1(x), h_2(x), \dots)$ of slots, and let $x_1, \dots, x_m$ be keys. Let $T_0, T_1, T_2, \dots$ be the tables during the insertion of $x_1, \dots, x_m$, as defined in [Tables and memories during open-addressing insertions](oa-insertion-states.md): $T_k$ is the table after the first $k$ insertions if $k \le m$, and $T_k = T_m$ if $k \ge m$. Suppose that, for every $i$ with $1 \le i \le m$, the slot in which $\mathcal{A}$ places $x_i$ is empty in $T_{i-1}$.

Let $1 \le i \le m$, and let $j$ be the [probe complexity](oa-probe-complexity.md) of $x_i$. Then for every $k \ge i$ the slot $h_j(x_i)$ holds the key $x_i$ in the table $T_k$. In particular, the $j$ probes $h_1(x_i), \dots, h_j(x_i)$ reach a slot that holds $x_i$ in $T_k$.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2).
