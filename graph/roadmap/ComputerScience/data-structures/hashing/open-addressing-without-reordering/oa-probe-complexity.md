# Probe complexity in open addressing without reordering

Let $\mathcal{A}$ be an [insertion algorithm](oa-insertion-algorithm.md) for $n$ slots and a set $K$ of keys, let $h$ assign to each key $x \in K$ a probe sequence $h(x) = (h_1(x), h_2(x), \dots)$ of slots, and let $x_1, \dots, x_m$ be keys, inserted by $\mathcal{A}$ one after another into the empty table. For $1 \le i \le m$ let $s_i$ be the slot in which $\mathcal{A}$ places $x_i$, as defined in [Tables and memories during open-addressing insertions](oa-insertion-states.md). The *probe complexity* of $x_i$ is the least index $j \ge 1$ with $h_j(x_i) = s_i$. Such an index exists, since $\mathcal{A}$ selects $s_i$ from the probe sequence of $x_i$.

See [Position of a stored key and its probe complexity](oa-position-at-probe-complexity.md) for finding a key with this number of probes when every key is placed in an empty slot.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2).
