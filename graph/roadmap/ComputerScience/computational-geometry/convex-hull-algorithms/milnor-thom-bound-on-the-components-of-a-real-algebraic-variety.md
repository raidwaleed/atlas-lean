# The Milnor–Thom bound on the components of a real algebraic variety

**Theorem.** Let $N \ge 1$ and $d \ge 2$ be integers, and let $V \subseteq \mathbb{R}^N$ be the set of common zeros of finitely many real polynomials in $N$ variables, each of degree at most $d$. The number of polynomials is arbitrary. Then $V$ has finitely many connected components, and at most

$$d\,(2d-1)^{N-1}$$

of them.

## Remarks

The sources' claims beyond the statement above.

- Milnor's Theorem 2 (p. 275) bounds all Betti numbers together. Let $V \subseteq \mathbb{R}^m$ be defined by finitely many polynomial equations of degree at most $k$, where $m, k \ge 1$, and take as its $q$-th Betti number the rank of the Čech cohomology group $H^q(V)$ over a fixed field. Then the Betti numbers of $V$ add up to at most $k(2k-1)^{m-1}$. The number of components is the Betti number for $q = 0$, so it obeys the same bound. Milnor notes that Thom has similar results.
- Ben-Or uses this to count components (Section 3, proof of Theorem 2). Let $V \subseteq \mathbb{R}^n$ be given by equations and $h$ inequalities between polynomials of degree at most $d$, as in the [bound for basic semialgebraic sets](components-bound-for-basic-semialgebraic-sets.md), with $d \ge 2$ and $n + h \ge 1$. Shrinking the strict inequalities gives a subset $V_\varepsilon$ that still meets every component of $V$, and $V_\varepsilon$ is the projection of a variety $W \subseteq \mathbb{R}^{n+h}$ defined by polynomials of degree at most $d$. With $\#$ for the number of components, $\#V \le \#V_\varepsilon \le \#W \le d(2d-1)^{n+h-1}$. Ben-Or also states that $\#V$ is finite for the sets he considers.

## Sources

- J. Milnor, "On the Betti numbers of real varieties", *Proceedings of the American Mathematical Society* 15 (1964), 275–280, <https://doi.org/10.1090/S0002-9939-1964-0161339-9>: Theorem 2.
- R. Thom, "Sur l'homologie des variétés algébriques réelles", in *Differential and Combinatorial Topology* (A Symposium in Honor of Marston Morse), Princeton University Press, 1965, 255–265.
- M. Ben-Or, "Lower bounds for algebraic computation trees", *Proceedings of the 15th Annual ACM Symposium on Theory of Computing*, 1983, pp. 80–86, <https://doi.org/10.1145/800061.808735>: Section 3, proof of Theorem 2.
