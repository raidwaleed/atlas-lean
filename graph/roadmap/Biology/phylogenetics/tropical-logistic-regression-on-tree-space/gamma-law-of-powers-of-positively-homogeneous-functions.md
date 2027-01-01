# Gamma law of powers of positively homogeneous functions

Let $E$ be a real normed space of finite dimension $n \ge 1$ with a Haar measure $\nu$ on its Borel sets, for instance $\mathbb{R}^n$ with Lebesgue measure. Let $d : E \to \mathbb{R}$ satisfy $d(\alpha x) = \alpha\, d(x)$ for all real $\alpha \ge 0$ and all $x \in E$. Let $i \ge 1$ be an integer such that $x \mapsto d(x)^i$ is Borel measurable, let $w \in E$, and let $\sigma, c > 0$. Let $X$ be a random point of $E$ whose probability density with respect to $\nu$ is

$$x \mapsto c\,\exp\!\Big(-\frac{d(x-w)^i}{i\,\sigma^i}\Big).$$

Then $d(X - w)^i$ has the gamma law with shape $n/i$ and rate $1/(i\sigma^i)$, that is, with scale $i\sigma^i$.

In particular, on $\mathbb{R}^e$ with $e \ge 1$ and $d$ the Euclidean norm, $\lVert X - w\rVert^i$ has the gamma law with shape $e/i$ and rate $1/(i\sigma^i)$.

See [Gamma law of powers of the tropical distance to the centre](gamma-law-of-powers-of-the-tropical-distance.md) for the case of the tropical metric.

## Proof sketch

Put $r = 1/(i\sigma^i)$. Translation invariance reduces the claim to $w = 0$. For $z < r$, homogeneity and the change of variables $y = \alpha x$ with $\alpha^i = (r-z)/r$ give

$$\int_E \exp\!\big(-(r-z)\,d(x)^i\big)\,d\nu(x) = \Big(1-\frac{z}{r}\Big)^{-n/i} \int_E \exp\!\big(-r\,d(y)^i\big)\,d\nu(y).$$

So the moment generating function of $d(X)^i$ at $z < r$ is $(1 - z/r)^{-n/i}$, which is the one of the gamma law with shape $n/i$ and rate $r$.

In the same way

$$\int_E \exp\!\Big(-\frac{d(x)^i}{i\,\sigma^i}\Big)\,d\nu(x) = \sigma^n \int_E \exp\!\Big(-\frac{d(x)^i}{i}\Big)\,d\nu(x).$$

Both formulas also hold for $n = 0$, where $d = 0$ and each integral is the mass of the point; the gamma law does not, since $d(X-w)^i = 0$ there.

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Definition 1, Proposition 1, Theorem 5 in Appendix B, Eq. (6), Propositions 3–4, Corollary 1, Appendix A). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
