# Tropical metric on the tropical projective torus

Let $e\ge 1$. The **tropical projective torus** $\mathbb{R}^e/\mathbb{R}\mathbf{1}$ is identified with $\mathbb{R}^{e-1}$ by sending the class of $v$ to $(v_2-v_1,\ldots,v_e-v_1)$. For points $x, y \in \mathbb{R}^{e-1}$ of the torus, the **tropical metric** (generalised Hilbert projective metric) is

$$d_{\mathrm{tr}}(x, y) = \max\{0,\, x_1-y_1,\ldots,x_{e-1}-y_{e-1}\} - \min\{0,\, x_1-y_1,\ldots,x_{e-1}-y_{e-1}\}.$$

In particular, if $v, w \in \mathbb{R}^e$ represent the two points, then

$$d_{\mathrm{tr}}(v, w) = \max_i (v_i - w_i) - \min_i (v_i - w_i),$$

because the numbers in the first formula are the differences $v_i-w_i$, each diminished by $v_1-w_1$.

See [Metric axioms for the tropical metric](metric-axioms-for-the-tropical-metric.md) for the properties of a metric.

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Definition 1, Proposition 1, Theorem 5 in Appendix B, Eq. (6), Propositions 3–4, Corollary 1, Appendix A). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
