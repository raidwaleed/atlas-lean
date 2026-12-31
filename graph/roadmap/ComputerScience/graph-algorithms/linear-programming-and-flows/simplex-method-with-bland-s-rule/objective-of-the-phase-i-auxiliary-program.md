# Objective of the Phase I auxiliary program

Let $m, n \ge 0$ be integers. The [Phase I auxiliary program](phase-i-auxiliary-program.md) of a system of $m$ linear equations in $n$ variables has the variables $x \in \mathbb{R}^n$ and $x^a \in \mathbb{R}^m$, and it maximizes

$$
w' = -\sum_{i=1}^{m} x^a_i .
$$

With the variables in the order $x_1, \dots, x_n, x^a_1, \dots, x^a_m$, its **objective vector** is the vector in $\mathbb{R}^{n+m}$ whose first $n$ entries are $0$ and whose last $m$ entries are $-1$.

See [Phase I objective in terms of the original variables](phase-i-objective-on-feasible-solutions.md) for the values of $w'$ on feasible solutions.

## Remarks

The source's claims beyond the statement above. The source first writes the auxiliary program as the minimization of $w = \sum_{i=1}^m x^a_i$ and then maximizes $w' = -w$ (§2.5, p. LP-15).

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", p. LP-15.
