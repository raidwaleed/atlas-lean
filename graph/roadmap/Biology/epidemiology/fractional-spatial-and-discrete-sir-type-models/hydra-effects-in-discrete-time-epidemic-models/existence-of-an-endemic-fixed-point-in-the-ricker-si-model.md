# Existence of an endemic fixed point in the Ricker SI model

Consider the Ricker SI model with maximal per-capita growth $r > 0$, density dependence $b > 0$, natural death probability $0 < d < 1$ and transmission coefficient $\beta > 0$, in which infected hosts have relative fecundity $w$ and extra mortality $\mu$ (a probability when $0 \le \mu \le 1$). See [Endemic fixed point of the Ricker SI model](endemic-fixed-point-of-the-ricker-si-model.md) for its equations and for the definition of an endemic fixed point.

Let $0 \le w \le 1$ and $\mu \ge 0$, and put

$$\nu = (1 - d)(1 - \mu), \qquad C = \frac{b(1 - \nu)}{\beta(1 - d)}.$$

The model has an endemic fixed point if and only if

$$\frac dr < e^{-C}.$$

See [Uniqueness of the endemic fixed point in the Ricker SI model](uniqueness-of-the-endemic-fixed-point-in-the-ricker-si-model.md) for uniqueness, under the hypotheses stated there.

## Remarks

The source's claims beyond the statement above. For $w < 1$ the source's proof of Lemma 4 (App. B.5) uses the convexity condition $C \ge 3$. The statement above does not need it.

## Proof sketch

(outline; not compared with the source's proof)

The fixed-point equations reduce to a single equation $\ln(1 - Cz) = g(z)$ in $z = \beta I^*/(bS^*)$; the left side is strictly concave on $(0, 1/C)$ and, when $g$ is strictly convex, the graphs meet at a positive $z$ at most once, and exactly once iff $d/r < e^{-C}$. Here

$$g(z) = -\frac{z}{1 + kz}\,\ln\frac{r(1 + kz)}{d + (1 - d)Cz}, \qquad k = \frac{wb}{\beta}.$$

## Sources

- L. F. Strube, S. Elgart, L. M. Childs, "Infection-induced increases to population size during cycles in a discrete-time epidemic model", *Journal of Mathematical Biology* (2024), Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B, <https://doi.org/10.1007/s00285-024-02074-z> (PMC11006791).
