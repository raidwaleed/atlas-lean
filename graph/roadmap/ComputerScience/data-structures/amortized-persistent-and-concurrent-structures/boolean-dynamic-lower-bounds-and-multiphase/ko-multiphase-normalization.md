# Ko's single-bit normalization of the multiphase problem

Fix natural numbers $n, m, s, w$, a function $f : \{0,1\}^n \times \{0,1\}^n \to \{-1, 1\}$, a real number $t_u \ge 0$, and a natural number $t_{tot}(x, y, i)$ for every $x = (x_1, \dots, x_m)$ with $x_1, \dots, x_m \in \{0,1\}^n$, every $y \in \{0,1\}^n$ and every $i \in \{1, \dots, m\}$. A structure with $s$ memory cells of $w$ bits each works as follows.

- It preprocesses $x$ into some contents of its memory. This is not charged.
- The bits of $y$ arrive one at a time, as $n$ single-bit updates: for $j = 1, \dots, n$ in this order, it runs the update program for the position $j$ and the bit $y_j$ on the current memory.
- For an index $i$, it runs the query program for $i$ on the memory that the $n$ updates leave.

The programs are deterministic programs of the [cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md), where each read and each write of a cell is one probe. An update program is chosen from $j$ and $y_j$ alone, and a query program from $i$ alone; only the contents of the memory are passed on.

The structure solves the multiphase problem for $f$ in Ko's normalization, with update budget $t_u$ and query probe counts $t_{tot}$, when, for all $x$ and $y$,

- each of the $n$ updates makes at most $t_u$ probes;
- for every index $i$, the query returns $f(x_i, y)$ and makes exactly $t_{tot}(x, y, i)$ probes.

The bound on the updates is also required when $m = 0$, where there is no query.

## Remarks

See [Pătraşcu's multiphase problem](multiphase-problem.md) for the version in which $y$ arrives as a whole; the number of strings, here $m$, is called $k$ there.

A function with values in $\{0, 1\}$, such as the inner product over $\mathbb{F}_2$, is covered by writing $1$ for the value $0$ and $-1$ for the value $1$. This changes the answers that the queries return, not the probes. This is not part of the definition.

## Sources

- Young Kun Ko, "An Omega((log n / log log n)^2) Cell-Probe Lower Bound for Dynamic Boolean Data Structures", FOCS (2026), arXiv:2603.25914.
