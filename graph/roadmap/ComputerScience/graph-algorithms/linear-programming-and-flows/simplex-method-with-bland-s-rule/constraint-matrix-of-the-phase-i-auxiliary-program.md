# Constraint matrix of the Phase I auxiliary program

Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$, inequalities between vectors being componentwise. With the variables $x \in \mathbb{R}^n$ and one *artificial variable* $x^a_i$ for each row $i = 1, \dots, m$, consider the constraints

$$
A x + I x^a = b, \quad x \ge 0, \quad x^a \ge 0,
$$

where $I$ is the $m \times m$ identity matrix. When $b \ge 0$, these are the constraints of the [Phase I auxiliary program](phase-i-auxiliary-program.md) of the system $Ax = b$, $x \ge 0$. With the variables in the order $x_1, \dots, x_n, x^a_1, \dots, x^a_m$, their **constraint matrix** is the $m \times (n + m)$ matrix

$$
(A \;\; I),
$$

whose first $n$ columns are the columns of $A$ and whose last $m$ columns are the columns of $I$. The definition does not need $b \ge 0$.

See [Objective of the Phase I auxiliary program](objective-of-the-phase-i-auxiliary-program.md) for the linear function that the program maximizes, and [Basis of artificial variables in the Phase I auxiliary program](artificial-variables-as-a-feasible-basis.md) for the rank of this matrix and the columns of the artificial variables.

## Remarks

The source's claims beyond the statement above. The source assumes $b \ge 0$ and notes that this loses no generality, since constraints may be multiplied by $-1$ (§2.5, p. LP-15).

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", p. LP-15.
