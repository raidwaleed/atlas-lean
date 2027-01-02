# Pătraşcu's multiphase problem

Fix natural numbers $n, k, s, w$, a function $f : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ and real numbers $t_u, t_q \ge 0$. In the *multiphase problem* for $f$, a structure with $s$ memory cells of $w$ bits each works in three phases.

- In Phase I it receives $x_1, \dots, x_k \in \{0,1\}^n$ and preprocesses them into some contents of its memory. This is not charged.
- In Phase II it receives $y \in \{0,1\}^n$ and may update its memory.
- In Phase III it receives an index $i \in \{1, \dots, k\}$ and must output $f(x_i, y)$.

Phases II and III run deterministic programs of the [cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md). The program of Phase II is chosen from $y$ alone, and the program of Phase III from $i$ alone; between the phases only the contents of the memory are passed on. Each read and each write of a cell is one probe.

The structure solves the multiphase problem for $f$ with budgets $t_u$ and $t_q$ when, for all $x_1, \dots, x_k$ and all $y$,

- Phase II makes at most $n t_u$ probes in total, a budget of $t_u$ probes per bit of $y$;
- for every index $i$, Phase III, run on the memory that Phase II leaves, returns $f(x_i, y)$ and makes at most $t_q$ probes.

The bound on Phase II is also required when $k = 0$, where there is no query.

## Remarks

If the programs may use random bits, a structure solves the problem when it meets the same conditions for every outcome of these bits. Negating the answer then still passes from one problem to its complement. This is not part of the definition.

See [Ko's single-bit normalization of the multiphase problem](ko-multiphase-normalization.md) for the version in which the bits of $y$ arrive as $n$ separate updates.

See [Time budgets of the multiphase problem](multiphase-time-budgets.md) for the version in which one parameter bounds the times of the three phases.

See [Set disjointness and set intersection in the multiphase problem](multiphase-disjointness-and-intersection.md) for the function $f$ of the original version.

## Sources

- Mihai Pătraşcu, "Towards Polynomial Lower Bounds for Dynamic Problems", STOC (2010).
- Young Kun Ko, "An Omega((log n / log log n)^2) Cell-Probe Lower Bound for Dynamic Boolean Data Structures", FOCS (2026), arXiv:2603.25914.
