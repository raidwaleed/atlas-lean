# Tables and memories during open-addressing insertions

Let $\mathcal{A}$ be an [insertion algorithm](oa-insertion-algorithm.md) for $n$ slots and a set $K$ of keys, with set of memories $M$ and initial memory $\mu_0$. Let $h$ assign to each key $x \in K$ a probe sequence $h(x) = (h_1(x), h_2(x), \dots)$ of slots, and let $x_1, \dots, x_m$ be keys, not necessarily distinct. The *states during the insertions* are pairs $(T_i, \mu_i)$ for $i = 0, 1, 2, \dots$, where $T_i$ is an [open-addressing hash table](../open-addressing/open-addressing.md) with $n$ slots, each empty or holding a key (paired with a trivial value), and $\mu_i \in M$. They are defined as follows.

- $T_0$ is the empty table, and $\mu_0$ is the initial memory.
- For $0 \le i < m$, run the program of $\mathcal{A}$ for the memory $\mu_i$, the key $x_{i+1}$ and the probe sequence $h(x_{i+1})$, with every inspection answered from the table $T_i$. It returns an index $j$ and a memory, which is $\mu_{i+1}$. The slot in which $\mathcal{A}$ places $x_{i+1}$ is $s_{i+1} = h_j(x_{i+1})$. The table $T_{i+1}$ holds $x_{i+1}$ in the slot $s_{i+1}$ and agrees with $T_i$ in every other slot.
- For $i \ge m$, $(T_{i+1}, \mu_{i+1}) = (T_i, \mu_i)$.

In particular no insertion moves a key to another slot. If the slot $s_{i+1}$ already holds a key in $T_i$, that key is overwritten.

See [Open-addressed hash table without reordering](oa-without-reordering-model.md) for the condition that each key is placed in an empty slot.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2).
