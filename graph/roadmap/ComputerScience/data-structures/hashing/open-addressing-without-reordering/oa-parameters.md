# Parameters of open addressing without reordering

*Parameters of open addressing without reordering* are a natural number $n$, the number of slots, and a real number $\delta$ with $0 < \delta < 1$ such that $\delta n$ is a positive integer. In particular $n \ge 1$ and $\delta \ge 1/n$.

See [Open-addressed hash table without reordering](oa-without-reordering-model.md) for the hash tables with these parameters, and for the condition that they satisfy for every list of $n - \delta n$ distinct keys.

## Remarks

If $n - \delta n$ keys are inserted one after another into an empty table with $n$ slots, each into a slot that is empty at that moment, then exactly $\delta n$ slots are empty at the end. This is not part of the definition.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2).
