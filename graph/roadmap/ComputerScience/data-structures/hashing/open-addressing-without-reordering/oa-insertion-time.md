# Insertion time in open addressing without reordering

Let $\mathcal{A}$ be an [insertion algorithm](oa-insertion-algorithm.md) for $n$ slots and a set $K$ of keys, let $h$ assign to each key $x \in K$ a probe sequence $h(x) = (h_1(x), h_2(x), \dots)$ of slots, and let $x_1, \dots, x_m$ be keys, inserted by $\mathcal{A}$ one after another into the empty table. For $1 \le i \le m$ let $T_{i-1}$ and $\mu_{i-1}$ be the table and the memory after the first $i - 1$ insertions, as defined in [Tables and memories during open-addressing insertions](oa-insertion-states.md). The *insertion time* of $x_i$ is the number of slot inspections that the program of $\mathcal{A}$ makes for the memory $\mu_{i-1}$, the key $x_i$ and the probe sequence $h(x_i)$ when every inspection is answered from $T_{i-1}$. A slot that is inspected twice counts twice.

See [Probe complexity in open addressing without reordering](oa-probe-complexity.md) for the first position of the chosen slot in the probe sequence.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2).
