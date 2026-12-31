# Phase I objective in terms of the original variables

Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$ with $b \ge 0$, inequalities between vectors being componentwise. Let $(x, x^a)$ be a feasible solution of the [Phase I auxiliary program](phase-i-auxiliary-program.md) of the system $Ax = b$, $x \ge 0$, that is, let $x \in \mathbb{R}^n$ and $x^a \in \mathbb{R}^m$ satisfy $Ax + Ix^a = b$, $x \ge 0$ and $x^a \ge 0$, where $I$ is the $m \times m$ identity matrix. Then the [objective](objective-of-the-phase-i-auxiliary-program.md) $w' = -\sum_{i=1}^m x^a_i$ of the program satisfies

$$
w' = -e^\top b + (e^\top A) x,
$$

where $e \in \mathbb{R}^m$ is the vector of ones.

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", p. LP-15.
