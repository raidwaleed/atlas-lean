# Insertion algorithm for open addressing without reordering

Let $n$ be a natural number, the number of slots, and let $K$ be a set of keys. A *probe sequence* is an infinite sequence $p = (p_1, p_2, \dots)$ of slots. An *insertion algorithm* $\mathcal{A}$ for $n$ slots and the keys $K$ consists of

- a set $M$ of memories;
- an initial memory $\mu_0 \in M$;
- for every memory $\mu \in M$, every key $x \in K$ and every probe sequence $p$, a program that inspects slots one at a time. The answer to an inspection is either a key, the one held in the slot, or that the slot is empty. The choice of each slot may depend on the earlier answers. Whatever the answers are, the program ends after finitely many inspections, possibly none, and returns an index $j \ge 1$ and a memory $\mu' \in M$.

The index $j$ selects the slot $p_j$ for the key $x$, and $\mu'$ is the memory after the insertion. The definition does not ask that the slot $p_j$ be empty.

See [Tables and memories during open-addressing insertions](oa-insertion-states.md) for the insertion of several keys, and [Open-addressed hash table without reordering](oa-without-reordering-model.md) for the condition that keys are placed in empty slots.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2).
