# Uniqueness of the endemic fixed point in the Ricker SI model

Consider the Ricker SI model with maximal per-capita growth $r > 0$, density dependence $b > 0$, natural death probability $0 < d < 1$ and transmission coefficient $\beta > 0$, in which infected hosts have relative fecundity $w$ and extra mortality $\mu$ (a probability when $0 \le \mu \le 1$). See [Endemic fixed point of the Ricker SI model](endemic-fixed-point-of-the-ricker-si-model.md) for its equations and for the definition of an endemic fixed point.

Let $0 \le w \le 1$ and $\mu \ge 0$, and put $\nu = (1 - d)(1 - \mu)$ and $C = b(1 - \nu)/(\beta(1 - d))$. If $d/r < e^{-C}$, then the model has exactly one endemic fixed point $(S^*, I^*)$.

See [Existence of an endemic fixed point in the Ricker SI model](existence-of-an-endemic-fixed-point-in-the-ricker-si-model.md) for the condition $d/r < e^{-C}$.

## Proof sketch

(outline; not compared with the source's proof)

The fixed-point equations reduce to a single equation $\ln(1 - Cz) = g(z)$ in $z = \beta I^*/(bS^*)$; the left side is strictly concave on $(0, 1/C)$ and, when $g$ is strictly convex, the graphs meet at a positive $z$ at most once, and exactly once iff $d/r < e^{-C}$. Here

$$g(z) = -\frac{z}{1 + kz}\,\ln\frac{r(1 + kz)}{d + (1 - d)Cz}, \qquad k = \frac{wb}{\beta}.$$

## Sources

- L. F. Strube, S. Elgart, L. M. Childs, "Infection-induced increases to population size during cycles in a discrete-time epidemic model", *Journal of Mathematical Biology* (2024), Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B, <https://doi.org/10.1007/s00285-024-02074-z> (PMC11006791).
