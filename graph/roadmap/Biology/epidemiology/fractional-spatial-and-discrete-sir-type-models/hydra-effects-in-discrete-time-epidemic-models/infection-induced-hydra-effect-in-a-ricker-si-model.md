# Infection-induced hydra effect in a Ricker SI model

Consider the Ricker SI model with maximal per-capita growth $r > 0$, density dependence $b > 0$, natural death probability $0 < d < 1$ and transmission coefficient $\beta > 0$, in which infected hosts have relative fecundity $w$ and extra mortality $\mu$ (a probability when $0 \le \mu \le 1$). See [Endemic fixed point of the Ricker SI model](endemic-fixed-point-of-the-ricker-si-model.md) for its equations and for the definition of an endemic fixed point.

Put $\bar S^* = \frac1b \ln\frac rd$; see [Disease-free fixed point of the Ricker SI model](disease-free-fixed-point-of-the-ricker-si-model.md) for the role of this number.

An *infection-induced* hydra effect means that the model has an endemic fixed point with $S^* + I^* > \bar S^*$.

Let $w \ge 0$ and $\mu \ge 0$. If

$$w < 1 - \frac{\beta}{b} \qquad\text{and}\qquad d \ge \frac12,$$

then every endemic fixed point $(S^*, I^*)$ satisfies $S^* + I^* > \bar S^*$. So, if the model has an endemic fixed point under these hypotheses, it has an infection-induced hydra effect.

See [Existence of an endemic fixed point in the Ricker SI model](existence-of-an-endemic-fixed-point-in-the-ricker-si-model.md) for the existence of an endemic fixed point, under the hypotheses stated there, and [Effective reproducing population at an endemic fixed point of the Ricker SI model](effective-population-at-an-endemic-fixed-point-of-the-ricker-si-model.md) for a bound on $S^* + wI^*$, under the hypotheses stated there.

## Remarks

The source's claims beyond the statement above. Numerically, hydra effects are most widespread when the disease-free population cycles: infection can enlarge the time-averaged population across period-doubling and chaotic regimes even where no fixed-point hydra effect exists.

See [Mortality and fecundity hydra effects at a fixed point of the Ricker SI model](mortality-and-fecundity-hydra-effects-in-the-ricker-si-model.md) for hydra effects with respect to a parameter.

## Proof sketch

(outline; not compared with the source's proof)

The total $S^* + I^*$ can exceed $\bar S^*$ when the infected class is large but contributes little to density dependence. The theorem asks for two things: low $w$, which at a given number of infected hosts reduces their contribution $wI^*$ to the effective density, and high natural turnover $d$ (so the growth term dominates).

## Sources

- L. F. Strube, S. Elgart, L. M. Childs, "Infection-induced increases to population size during cycles in a discrete-time epidemic model", *Journal of Mathematical Biology* (2024), Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B, <https://doi.org/10.1007/s00285-024-02074-z> (PMC11006791).
