# A lattice basis bounded in terms of the successive minima of a norm

Let $E$ be a real vector space of finite dimension $n \ge 1$ with a norm $\|\cdot\|$, and let $L \subset E$ be a lattice, that is, a discrete subgroup that spans $E$. For $1 \le i \le n$ let the $i$-th **successive minimum** $\lambda_i$ of $L$ be the smallest real number $r$ such that $L$ contains $i$ linearly independent vectors of norm at most $r$; it exists, because every ball contains only finitely many vectors of $L$. Then $L$ has a basis $b_1, \dots, b_n$ over $\mathbb{Z}$ such that, for $1 \le i \le n$,

$$
\|b_i\| \le \max \Bigl( \lambda_i,\ \tfrac12 (\lambda_1 + \dots + \lambda_i) \Bigr) .
$$

Since $\lambda_1 \le \dots \le \lambda_n$, it follows that $\|b_i\| \le \max(1, i/2)\, \lambda_i$.

For a convex body $K \subset E$ that is symmetric about $0$ and has $0$ in its interior, the gauge of $K$ is a norm whose unit ball is $K$, so the result applies to the successive minima of $K$.

## Expansion

There are linearly independent $a_1, \dots, a_n$ in $L$ with $\|a_i\| = \lambda_i$. Let $L_i$ be the intersection of $L$ with the span of $a_1, \dots, a_i$. Then $L_i / L_{i-1}$ is infinite cyclic, and $a_i$ is a nonzero multiple $m$ of a generator in this quotient, where $m \ge 1$ after a choice of sign. If $m = 1$ take $b_i = a_i$. If $m \ge 2$, a representative of the generator has the form $a_i/m + t_1 a_1 + \dots + t_{i-1} a_{i-1}$ with real $t_j$, and integer multiples of the $a_j$ can be subtracted so that $|t_j| \le 1/2$ for all $j < i$; this gives $b_i$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Cassels's book, in the chapter on successive minima, for a basis of a lattice whose vectors are bounded in terms of the successive minima, compare the statement with it and give the place.

## Depends on

- [A discrete subgroup is a lattice iff it has full rank](../../../../Geometry/discrete-geometry/discrete-subgroups-of-euclidean-space/discrete-full-rank-iff-is-zlattice.md)

## Proof depends on

- [Discrete subgroups of a finite-dimensional real normed space are lattices in their real spans](../../../../Geometry/discrete-geometry/discrete-subgroups-of-euclidean-space/exists-continuous-linear-equiv-prod-mem.md)

## Sources

- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959 (not read; unverified).
- P. M. Gruber and C. G. Lekkerkerker, *Geometry of Numbers*, second edition, North-Holland, 1987 (not read; unverified).
