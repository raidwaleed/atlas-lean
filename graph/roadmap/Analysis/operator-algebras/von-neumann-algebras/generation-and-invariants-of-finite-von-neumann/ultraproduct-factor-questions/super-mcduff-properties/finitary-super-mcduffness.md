# Finitary super McDuffness

Let $(N, \tau)$ be a II$_1$ factor, with no separability assumption. Write $(N)_1$ for the operator-norm unit ball of $N$, $\mathcal U(N)$ for its unitary group, $\lVert x \rVert_2 = \tau(x^* x)^{1/2}$, $[x, y] = xy - yx$, and $P_2(N)$ for the collection of pairs $(p, q)$ of projections in $N$ with $\tau(p) = \tau(q)$. The factor $N$ is **super McDuff in the finitary sense** if it is [McDuff in the finite-set sense](../finite-set-mcduffness.md) and, for every $\varepsilon > 0$ and every finite $F \subseteq (N)_1$, there are $\delta > 0$ and a finite $G \subseteq (N)_1$ such that every $(p, q) \in P_2(N)$ with $\lVert [x, p] \rVert_2 < \delta$ and $\lVert [x, q] \rVert_2 < \delta$ for all $x \in G$ admits $u \in \mathcal U(N)$ with

$$
\lVert u p u^* - q \rVert_2 < \varepsilon
\quad\text{and}\quad
\lVert [x, u] \rVert_2 < \varepsilon \text{ for every } x \in F.
$$

This is the extension of super McDuffness to arbitrary II$_1$ factors in Remark 3.2 of Goldbring, Jekel, Kunnawalkam Elayavalli and Pi, which combines the criterion of their Proposition 3.1 with the finite-set McDuff condition. Their Definition 3.3 gives uniform super McDuffness in that setting (arXiv:2303.02809v1).

## Depends on

- [Conventions for tracial ultraproduct questions](../tracial-ultraproduct-conventions.md)
- [Finite-set McDuffness](../finite-set-mcduffness.md)

## Proof depends on

None.

## Sources

- I. Goldbring, D. Jekel, S. Kunnawalkam Elayavalli and J. Pi, *Uniformly super McDuff II$_1$ factors*, Mathematische Annalen 391 (2025), 2757–2781, doi:10.1007/s00208-024-02959-w (not read; unverified); read in arXiv:2303.02809v1, whose numbering is used: §2.2, the definition of $P_2(M)$, p. 5; §3, Proposition 3.1, p. 6, and Remark 3.2, p. 7. <https://arxiv.org/abs/2303.02809v1>
