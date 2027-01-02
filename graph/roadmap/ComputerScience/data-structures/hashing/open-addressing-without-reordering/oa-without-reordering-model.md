# Open-addressed hash table without reordering

Let $n$ be a number of slots and $\delta$ a real number with $0 < \delta < 1$ such that $\delta n$ is a positive integer, as in [Parameters of open addressing without reordering](oa-parameters.md). Put $m = n - \delta n$, and let $K$ be a set of keys. An *open-addressed hash table without reordering* is a pair $(P, \mathcal{A})$ of

- a probability measure $P$ on the infinite *probe sequences* $(p_1, p_2, \dots)$ of slots, with the product $\sigma$-algebra;
- an [insertion algorithm](oa-insertion-algorithm.md) $\mathcal{A}$ for $n$ slots and the keys $K$,

with the following property. For every list $x_1, \dots, x_m$ of distinct keys in $K$, fixed in advance, and for almost every choice $h$ of a probe sequence $h(x) = (h_1(x), h_2(x), \dots)$ for each key $x \in K$: when $\mathcal{A}$ inserts $x_1, \dots, x_m$ one after another, starting from the empty table, it places each key in a slot that is empty at that moment. Here almost every refers to the product measure $\bigotimes_{x \in K} P$, under which the probe sequences of the keys are independent, each with law $P$. If $K$ has fewer than $m$ elements, there is no such list of keys, and the property holds for every $P$ and $\mathcal{A}$.

See [Tables and memories during open-addressing insertions](oa-insertion-states.md) for the single insertion, which moves no key, and for the slot in which a key is placed. See [Open addressing without reordering with possible failure](oa-with-possible-failure.md) for the variant in which an insertion may fail. See [Probe complexity in open addressing without reordering](oa-probe-complexity.md) and [Insertion time in open addressing without reordering](oa-insertion-time.md) for the two costs of a key.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305, Section 1 (pp. 1–2).
- Andrew C. Yao, "Uniform Hashing Is Optimal", Journal of the ACM 32(3) (1985).
