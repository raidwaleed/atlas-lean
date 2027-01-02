# Basis of artificial variables in the Phase I auxiliary program

Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$ with $b \ge 0$, inequalities between vectors being componentwise. Consider the [Phase I auxiliary program](phase-i-auxiliary-program.md) of the system $Ax = b$, $x \ge 0$, with the variables $x \in \mathbb{R}^n$ and $x^a \in \mathbb{R}^m$, the [constraint matrix](constraint-matrix-of-the-phase-i-auxiliary-program.md) $(A \;\; I)$, where $I$ is the $m \times m$ identity matrix, and the [objective](objective-of-the-phase-i-auxiliary-program.md) $w' = -\sum_{i=1}^m x^a_i$.

The matrix $(A \;\; I)$ has rank $m$, and its columns for the artificial variables $x^a_1, \dots, x^a_m$ form an invertible $m \times m$ matrix, so the artificial variables form a basis. In the [simplex dictionary](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md) of this basis the vector of basic coordinates is $b$. The basis is [feasible](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/is-feasible-basis.md), and its basic solution is $x = 0$, $x^a = b$.

## Remarks

The source's claims beyond the statement above. The source calls $x = 0$, $x^a = b$ an artificially created basic feasible solution (§2.5, p. LP-15).

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.5 "Phase I of the Simplex Method", p. LP-15.
