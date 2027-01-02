# Mahler's compactness criterion for sets of lattices in Euclidean space

Let $n \ge 1$. A lattice in $\mathbb{R}^n$ is a discrete subgroup that spans $\mathbb{R}^n$; it is the set $M \mathbb{Z}^n$ for a real invertible $n \times n$ matrix $M$, whose columns are a basis of the lattice, and its determinant is $|\det M|$. A sequence of lattices $\Lambda_1, \Lambda_2, \dots$ **converges** to a lattice $\Lambda$ if there are matrices $M_j$ and $M$, whose columns are bases of $\Lambda_j$ and $\Lambda$, such that $M_j \to M$ entry by entry.

Let $\mathcal{L}$ be a set of lattices in $\mathbb{R}^n$, and let $|\cdot|$ be the Euclidean norm. The following are equivalent.

1. Every sequence of lattices in $\mathcal{L}$ has a subsequence that converges to a lattice in $\mathbb{R}^n$, which need not be in $\mathcal{L}$.
2. There are real numbers $D > 0$ and $r > 0$ such that every $\Lambda \in \mathcal{L}$ has determinant at most $D$ and satisfies $|x| \ge r$ for all nonzero $x \in \Lambda$.

## Expansion

If the second condition holds, a weak form of Minkowski's second theorem bounds the last minimum of each lattice in $\mathcal{L}$ in terms of $n$, $D$ and $r$, so each has a basis in one bounded set. Minkowski's bound for the first minimum gives a positive lower bound for the determinants. So a subsequence of the matrices of these bases converges, and the limit is invertible. Conversely, along a convergent sequence the determinants converge; and if nonzero vectors $M_j u_j$ with $u_j \in \mathbb{Z}^n$ tended to $0$, then $u_j$ would tend to $0$, which is impossible for nonzero integer vectors. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Cassels's book for Mahler's compactness theorem, compare the statement and the definition of convergence with it and give the place.

## Depends on

- [A discrete subgroup is a lattice iff it has full rank](../../../../Geometry/discrete-geometry/discrete-subgroups-of-euclidean-space/discrete-full-rank-iff-is-zlattice.md)
- [Basis matrix of a lattice](../../uniform-distribution-metric/reverse-minkowski-theorem/b.md)
- [Determinant of a lattice](../../uniform-distribution-metric/reverse-minkowski-theorem/determinant.md)

## Proof depends on

- [A lattice basis bounded in terms of the successive minima of a norm](basis-bounded-by-successive-minima.md)
- [A weak form of Minkowski's second theorem](../../uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum-pow-mul-last-minimum-le.md)
- [Minkowski's bound for the first minimum of a lattice](../../uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum-le-sqrt-finrank-mul-covolu.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)

## Sources

- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959 (not read; unverified).
- K. Mahler, "On lattice points in n-dimensional star bodies. I. Existence theorems", *Proceedings of the Royal Society of London, Series A* 187 (1946), 151–187 (not read; unverified).
