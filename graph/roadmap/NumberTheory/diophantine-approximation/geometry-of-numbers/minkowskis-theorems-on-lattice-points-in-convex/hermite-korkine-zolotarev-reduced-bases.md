# Hermite–Korkine–Zolotarev reduced bases and the successive minima

Let $E$ be a Euclidean space of dimension $n \ge 1$ with norm $|\cdot|$, and let $L \subset E$ be a lattice, that is, a discrete subgroup that spans $E$. For a basis $b_1, \dots, b_n$ of $L$ over $\mathbb{Z}$ let $\pi_i$ be the orthogonal projection of $E$ onto the orthogonal complement of the span of $b_1, \dots, b_{i-1}$, so that $\pi_1$ is the identity. Put $b_i^* = \pi_i(b_i)$, which is not zero, and $\mu_{ij} = \langle b_i, b_j^* \rangle / |b_j^*|^2$ for $j < i$. The basis is **Hermite–Korkine–Zolotarev reduced** if

- for $1 \le i \le n$, the vector $b_i^*$ is a shortest nonzero vector of $\pi_i(L)$, and
- $|\mu_{ij}| \le 1/2$ for $1 \le j < i \le n$.

For $1 \le i \le n$ let $\lambda_i$ be the smallest real number $r$ such that $L$ contains $i$ linearly independent vectors of norm at most $r$. Then $L$ has a Hermite–Korkine–Zolotarev reduced basis, and every such basis satisfies, for $1 \le i \le n$,

$$
\frac{4}{i + 3}\, \lambda_i^2 \le |b_i|^2 \le \frac{i + 3}{4}\, \lambda_i^2 .
$$

## Expansion

For the existence, in dimension $1$ take a shortest nonzero vector; for $n \ge 2$ take a shortest nonzero vector $b_1$ of $L$, lift a reduced basis of the projected lattice $\pi_2(L)$, which has dimension $n - 1$, and subtract integer multiples of earlier vectors to make the $\mu_{ij}$ small. For the upper bound, among $i$ linearly independent vectors of $L$ of norm at most $\lambda_i$ one has a nonzero projection under $\pi_i$, so $|b_i^*| \le \lambda_i$; then use that $|b_i|^2$ is the sum of $|b_i^*|^2$ and the $\mu_{ij}^2 |b_j^*|^2$ for $j < i$. For the lower bound, $\pi_j(b_i)$ is a nonzero vector of $\pi_j(L)$ for $j \le i$, so $|b_j^*| \le |b_i|$, and the same sum bounds $|b_1|, \dots, |b_i|$ in terms of $|b_i|$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Lagarias, Lenstra and Schnorr for the bounds of the vectors of a reduced basis by the successive minima, compare the statement and the definition with it and give the place.

## Depends on

- [A discrete subgroup is a lattice iff it has full rank](../../../../Geometry/discrete-geometry/discrete-subgroups-of-euclidean-space/discrete-full-rank-iff-is-zlattice.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)

## Proof depends on

None.

## Related topics

- [The block Korkine–Zolotarev (BKZ) reduction algorithm](../../../../ComputerScience/algebraic-and-numerical-algorithms/lattice-basis-reduction/bkz-algorithm.md)

## Sources

- J. C. Lagarias, H. W. Lenstra, Jr. and C. P. Schnorr, "Korkin–Zolotarev bases and successive minima of a lattice and its reciprocal lattice", *Combinatorica* 10 (1990), 333–348 (not read; unverified).
