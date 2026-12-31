# Open addressing without reordering with possible failure

Let $n$ be a number of slots and $\delta$ a real number with $0 < \delta < 1$ such that $\delta n$ is a positive integer, as in [Parameters of open addressing without reordering](oa-parameters.md), and let $K$ be a set of keys. An *open-addressed hash table without reordering that allows failure* consists of

- a probability measure $P$ on the infinite probe sequences $(p_1, p_2, \dots)$ of slots, with the product $\sigma$-algebra;
- an [insertion algorithm](oa-insertion-algorithm.md) $\mathcal{A}$ for $n$ slots and the keys $K$, with a set $M$ of memories;
- a *failure signal*, a function that assigns to each memory in $M$ one of the values "failed" and "not failed". It is read from the memory that $\mathcal{A}$ returns when it inserts a key.

The definition contains no guarantee that insertions succeed.

In this model the probe sequences of the keys are drawn independently, each with law $P$. The insertion of a key fails when the memory returned for it signals failure, or when the slot selected for it is occupied. The insertions then end, and the key is not written into the table. These conventions say how the table is used; they are not conditions in the definition.

See [Open-addressed hash table without reordering](oa-without-reordering-model.md) for the condition that, almost surely, keys are placed in empty slots.

## Remarks

The source's claims beyond the statement above. In the funnel construction of Farach-Colton, Krapivin and Kuszmaul (Section 3, p. 12) an insertion may fail, and the success guarantee is stated separately.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2) and Section 3 (p. 12).
