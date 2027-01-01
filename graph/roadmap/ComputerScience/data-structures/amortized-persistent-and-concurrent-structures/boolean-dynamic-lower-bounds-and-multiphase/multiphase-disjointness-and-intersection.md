# Set disjointness and set intersection in the multiphase problem

In [Pătraşcu's multiphase problem](multiphase-problem.md), fix natural numbers $n, k, s, w$, budgets $t_u, t_q \ge 0$, a preprocessing of $x_1, \dots, x_k \in \{0,1\}^n$ into $s$ cells of $w$ bits, and a program of Phase II for each $y \in \{0,1\}^n$. Set disjointness is the function with $f(x, y) = 1$ if and only if there is no position at which $x$ and $y$ both have a $1$, and [set intersection](../../../../TheoryOfComputation/communication-complexity/randomized-and-distributional-communication/randomized-communication-protocols/disj-fn.md) is its negation.

Then there are programs of Phase III that, with the given preprocessing and the given programs of Phase II, solve the multiphase problem for set disjointness with budgets $t_u$ and $t_q$ if and only if there are programs of Phase III that, with the same preprocessing and the same programs of Phase II, solve it for set intersection with the same budgets.

## Remarks

Pătraşcu's original version uses set disjointness: Phase III must answer whether the set with characteristic vector $x_i$ is disjoint from the set with characteristic vector $y$. This is not part of the formal statement.

## Sources

- Mihai Pătraşcu, "Towards Polynomial Lower Bounds for Dynamic Problems", STOC (2010).
