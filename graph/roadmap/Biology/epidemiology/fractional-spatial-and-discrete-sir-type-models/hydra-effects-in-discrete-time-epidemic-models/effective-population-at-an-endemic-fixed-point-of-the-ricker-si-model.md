# Effective reproducing population at an endemic fixed point of the Ricker SI model

Consider the Ricker SI model with maximal per-capita growth $r > 0$, density dependence $b > 0$, natural death probability $0 < d < 1$ and transmission coefficient $\beta > 0$, in which infected hosts have relative fecundity $w$ and extra mortality $\mu$ (a probability when $0 \le \mu \le 1$). See [Endemic fixed point of the Ricker SI model](endemic-fixed-point-of-the-ricker-si-model.md) for its equations and for the definition of an endemic fixed point.

Put $\bar S^* = \frac1b \ln\frac rd$; see [Disease-free fixed point of the Ricker SI model](disease-free-fixed-point-of-the-ricker-si-model.md) for the role of this number.

Let $0 \le w \le 1$ and $\mu \ge 0$. Every endemic fixed point $(S^*, I^*)$ satisfies

$$S^* + wI^* \le \bar S^*.$$

See [Fitness cost and the effective population at an endemic fixed point of the Ricker SI model](fitness-cost-and-the-effective-population-of-the-ricker-si-model.md) for the strict inequality.

## Proof sketch

(outline; not compared with the source's proof)

The inequality $S^* + wI^* < \bar S^*$ reflects that Ricker reproduction depends only on the effective density $S + wI$, while the extra loss of infected hosts must be compensated by more reproduction per unit of this density, which occurs at lower effective density. Without an extra loss, that is, for $w = 1$ and $\mu = 0$, equality holds.

## Sources

- L. F. Strube, S. Elgart, L. M. Childs, "Infection-induced increases to population size during cycles in a discrete-time epidemic model", *Journal of Mathematical Biology* (2024), Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B, <https://doi.org/10.1007/s00285-024-02074-z> (PMC11006791).
