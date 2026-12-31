# Phase I auxiliary program

Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$ with $b \ge 0$, inequalities between vectors being componentwise. The *Phase I auxiliary program* of the system $Ax = b$, $x \ge 0$ has the variables $x \in \mathbb{R}^n$ and one *artificial variable* $x^a_i$ for each constraint $i = 1, \dots, m$, and is the linear program

$$
\max\; w' = -\sum_{i=1}^{m} x^a_i \quad \text{subject to} \quad A x + I x^a = b, \quad x \ge 0, \quad x^a \ge 0,
$$

where $I$ is the $m \times m$ identity matrix.

See [Constraint matrix of the Phase I auxiliary program](constraint-matrix-of-the-phase-i-auxiliary-program.md) and [Objective of the Phase I auxiliary program](objective-of-the-phase-i-auxiliary-program.md) for the two parts of the program, [Phase I objective in terms of the original variables](phase-i-objective-on-feasible-solutions.md) for the values of $w'$ on feasible solutions, and [Basis of artificial variables in the Phase I auxiliary program](artificial-variables-as-a-feasible-basis.md) for the basis formed by the artificial variables.

## Remarks

The source's claims beyond the statement above. The source notes that the restriction $b \ge 0$ loses no generality, since constraints may be multiplied by $-1$ (§2.5, p. LP-15).

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", p. LP-15.
