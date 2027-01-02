# Tropical Laplace distribution on the tropical projective torus

Let $e\ge 1$. The **tropical projective torus** $\mathbb{R}^e/\mathbb{R}\mathbf{1}$ is identified with $\mathbb{R}^{e-1}$ by sending the class of $v$ to $(v_2-v_1,\ldots,v_e-v_1)$, and Lebesgue measure on the torus means Lebesgue measure in these $e-1$ coordinates. Let $d_{\mathrm{tr}}$ be the [tropical metric](tropical-metric-on-the-tropical-projective-torus.md) on the torus. For a centre $\omega\in\mathbb{R}^e/\mathbb{R}\mathbf{1}$ and a scale $\sigma > 0$, the **tropical Laplace density** is

$$f(x) = \frac{1}{e!\,\sigma^{e-1}}\exp\!\Big(-\frac{d_{\mathrm{tr}}(x, \omega)}{\sigma}\Big), \qquad x \in \mathbb{R}^e/\mathbb{R}\mathbf{1}.$$

By the page [Normalising constant of the tropical Laplace density](normalising-constant-of-the-tropical-laplace-density.md) this function has integral $1$. The probability law on the whole torus with this density is called the **tropical Laplace distribution** with centre $\omega$ and scale $\sigma$.

See [Gamma law of powers of the tropical distance to the centre](gamma-law-of-powers-of-the-tropical-distance.md) for the law of the distance to the centre and [Lebesgue measure of dated trees in the tropical projective torus](lebesgue-measure-of-dated-trees-in-the-tropical-projective-torus.md) for the set of trees in the torus.

## Remarks

This is not part of the definition. The density is taken with respect to Lebesgue measure on the whole torus, and it is positive everywhere, so the support of the distribution is the whole torus. For at least three taxa the classes of the distance vectors of dated trees form a [set of Lebesgue measure zero](lebesgue-measure-of-dated-trees-in-the-tropical-projective-torus.md). So the distribution gives this set probability zero; a tree is a point at which the density is evaluated.

For the vectors $v$, $w$ of the pairwise distances of two trees on the same taxa, $d_{\mathrm{tr}}(v,w)$ is the difference between the largest and the smallest of the numbers $v_i-w_i$.

For the vector of the distances of all $e = \binom{m}{2}$ unordered pairs of $m \ge 2$ taxa, [the set of the classes of the distance vectors of dated trees](lebesgue-measure-of-dated-trees-in-the-tropical-projective-torus.md) consists of the classes of the vectors in $\mathbb{R}^e$ for which, for any three taxa, the largest of the three coordinates that belong to their pairs occurs at least twice. This set is a tropical linear space.

The normalising constant $e!\,\sigma^{e-1}$ and, for $e \ge 2$, the gamma law with shape $e-1$ belong to the law on the whole torus. For $m \ge 3$ taxa this law gives the set of trees probability zero, and the set is not invariant under translations; so a law on this set needs its own reference measure, and its normalising constant and the law of the distance depend on that measure. For three taxa the torus has dimension two and the set consists of the three rays of the classes of $(-t,0,0)$, $(0,-t,0)$, $(0,0,-t)$ with $t\ge0$. With centre $0$ and the measure $dt$ on each ray, the integral of $\exp(-d_{\mathrm{tr}}(x,0)/\sigma)$ over the set scales as $\sigma$, while on the torus it is $6\sigma^2$ and scales as $\sigma^2$.

The source's claims beyond the statement above. The source notes, before its Proposition 4, that the argument from homogeneity for the gamma law does not apply to distributions on the space of ultrametric trees; this is right for $m \ge 3$ taxa, a centre other than the class of $0$ and a reference measure whose support is the whole set of trees, since not every scaling about such a centre maps the set of trees into itself.

With centre $0$ and the measure $dt$ on the three rays above the argument does apply.

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Definition 1, Proposition 1, Theorem 5 in Appendix B, Eq. (6), Propositions 3–4, Corollary 1, Appendix A). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
