# Metric axioms for the tropical metric

Let $e\ge 1$ and let $d_{\mathrm{tr}}$ be the [tropical metric](tropical-metric-on-the-tropical-projective-torus.md) on the tropical projective torus $\mathbb{R}^e/\mathbb{R}\mathbf{1}$. For all points $x, y, z$ of the torus:

1. $d_{\mathrm{tr}}(x, y) \ge 0$;
2. $d_{\mathrm{tr}}(x, y) = d_{\mathrm{tr}}(y, x)$;
3. $d_{\mathrm{tr}}(x, y) = 0$ if and only if $x = y$;
4. $d_{\mathrm{tr}}(x, z) \le d_{\mathrm{tr}}(x, y) + d_{\mathrm{tr}}(y, z)$.

## Proof sketch

For representatives $v, w \in \mathbb{R}^e$ of two points, $d_{\mathrm{tr}}(v, w)$ is the largest of the numbers $(v_j - w_j) - (v_k - w_k)$ over all $j, k$. The case $j = k$ gives nonnegativity, exchanging $j$ and $k$ gives symmetry, and adding the bounds for two pairs of points gives the triangle inequality. If the largest of these numbers is $0$, then $v - w$ is a constant vector, so the two classes agree.

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Definition 1, Proposition 1, Theorem 5 in Appendix B, Eq. (6), Propositions 3–4, Corollary 1, Appendix A). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
