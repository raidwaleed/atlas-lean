# Gamma law of powers of the tropical distance to the centre

Let $e \ge 2$, let $\omega$ be a point of the tropical projective torus $\mathbb{R}^e/\mathbb{R}\mathbf{1}$, let $i \ge 1$ be an integer, and let $\sigma, c > 0$. Let $d_{\mathrm{tr}}$ be the [tropical metric](tropical-metric-on-the-tropical-projective-torus.md), and let $X$ be a random point of the torus whose probability density, with respect to Lebesgue measure in the $e-1$ coordinates $v_2-v_1,\ldots,v_e-v_1$, is

$$x \mapsto c\,\exp\!\Big(-\frac{d_{\mathrm{tr}}(x, \omega)^i}{i\,\sigma^i}\Big).$$

Then $d_{\mathrm{tr}}(X, \omega)^i$ has the gamma law with shape $(e-1)/i$ and rate $1/(i\sigma^i)$, that is, with scale $i\sigma^i$.

In particular, if $X$ has the [tropical Laplace distribution](tropical-laplace-distribution-on-the-tropical-projective-torus.md) with centre $\omega$ and scale $\sigma$, which is a case with $i = 1$, then $d_{\mathrm{tr}}(X, \omega)$ has the gamma law with shape $e-1$ and rate $1/\sigma$. For $i = 2$ the law of $X$ is called the tropical normal law.

## Remarks

The source's claims beyond the statement above. The source compares the distances of gene trees from the species tree with these gamma laws, to check that tropical rather than Euclidean noise fits samples of the multispecies coalescent.

## Proof sketch

In the coordinates above, $d_{\mathrm{tr}}(x, \omega) = d_{\mathrm{tr}}(x - \omega, 0)$, and $x \mapsto d_{\mathrm{tr}}(x, 0)$ is continuous and positively homogeneous on $\mathbb{R}^{e-1}$.

The proof uses [Gamma law of powers of positively homogeneous functions](gamma-law-of-powers-of-positively-homogeneous-functions.md).

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Definition 1, Proposition 1, Theorem 5 in Appendix B, Eq. (6), Propositions 3–4, Corollary 1, Appendix A). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
