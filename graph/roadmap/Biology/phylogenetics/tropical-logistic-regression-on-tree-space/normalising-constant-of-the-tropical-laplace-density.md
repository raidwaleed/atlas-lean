# Normalising constant of the tropical Laplace density

Let $e \ge 1$, let $\omega$ be a point of the tropical projective torus $\mathbb{R}^e/\mathbb{R}\mathbf{1}$, and let $\sigma > 0$. With $d_{\mathrm{tr}}$ the [tropical metric](tropical-metric-on-the-tropical-projective-torus.md) and Lebesgue measure in the $e-1$ coordinates $v_2-v_1,\ldots,v_e-v_1$ of the torus,

$$\int_{\mathbb{R}^e/\mathbb{R}\mathbf{1}} \exp\!\Big(-\frac{d_{\mathrm{tr}}(x, \omega)}{\sigma}\Big)\,dx = e!\,\sigma^{e-1}.$$

For $e = 1$ the torus is a single point of mass one, and both sides are $1$. In particular, the density of the [tropical Laplace distribution](tropical-laplace-distribution-on-the-tropical-projective-torus.md) with centre $\omega$ and scale $\sigma$ has integral $1$.

## Proof sketch

For $r > 0$ the ball $\{x : d_{\mathrm{tr}}(x, \omega) \le r\}$ has volume $e\,r^{e-1}$. Write $\exp(-d/\sigma) = \int_d^\infty \sigma^{-1}e^{-r/\sigma}\,dr$ with $d = d_{\mathrm{tr}}(x, \omega)$ and exchange the two integrals: the integral is

$$\int_0^\infty \sigma^{-1} e^{-r/\sigma}\, e\, r^{e-1}\,dr = e\,\Gamma(e)\,\sigma^{e-1} = e!\,\sigma^{e-1}.$$

For $e \ge 2$ one can also integrate $e^{-r/\sigma}$ against the derivative $e(e-1)\,r^{e-2}$ of the volume of the ball with respect to its radius, which gives

$$\int_0^\infty e^{-r/\sigma}\, e(e-1)\, r^{e-2}\,dr = e(e-1)\,\Gamma(e-1)\,\sigma^{e-1} = e!\,\sigma^{e-1}.$$

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Definition 1, Proposition 1, Theorem 5 in Appendix B, Eq. (6), Propositions 3–4, Corollary 1, Appendix A). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
