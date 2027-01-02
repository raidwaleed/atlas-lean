# Mortality and fecundity hydra effects at a fixed point of the Ricker SI model

Consider the Ricker SI model with maximal per-capita growth $r > 0$, density dependence $b > 0$, natural death probability $0 < d < 1$ and transmission coefficient $\beta > 0$, in which infected hosts have relative fecundity $w \in [0,1]$ (fecundity reduction $\tilde w = 1 - w$) and extra mortality $\mu \ge 0$ (a probability when $\mu \le 1$). See [Endemic fixed point of the Ricker SI model](endemic-fixed-point-of-the-ricker-si-model.md) for its equations. The total population is $T = S + I$.

**Definition.** At a fixed point $(S^*, I^*)$, a *classical* hydra effect with respect to a fitness-reducing parameter $\alpha \in \{\tilde w, \mu\}$ means $\partial T^*/\partial\alpha > 0$; at a $k$-cycle, the cycle average of $\partial T_i^*/\partial\alpha$ is positive.

**Theorem (mortality hydra implies fecundity hydra).** Let $(S^*, I^*)$ be a fixed point with $S^*, I^* \ge 0$. If $\ln\frac rd < \dfrac{wbd}{\beta(1 - d)}$ and there is a classical hydra effect in $\mu$ at the fixed point ($\partial T^*/\partial\mu > 0$), then there is also one in the fecundity reduction ($\partial T^*/\partial\tilde w > 0$).

## Depends on

- [Endemic fixed point of the Ricker SI model](endemic-fixed-point-of-the-ricker-si-model.md)

## Proof depends on

- [Existence of an endemic fixed point in the Ricker SI model](existence-of-an-endemic-fixed-point-in-the-ricker-si-model.md)
- [Disease-free fixed point of the Ricker SI model](disease-free-fixed-point-of-the-ricker-si-model.md)

## Remarks

For $0 \le w \le 1$ and $\mu \ge 0$ the first hypothesis of the theorem alone excludes an endemic fixed point; this is the Lean theorem `Domains.Biology.Epidemiology.RickerSIHydraEffect.Params.not_isEndemicFixedPoint_of_log_lt`.

## Expansion

- The condition $S^*, I^* \ge 0$ is derived here. A good expansion compares the statement and this condition with the source.

## Sources

- L. F. Strube, S. Elgart, L. M. Childs, "Infection-induced increases to population size during cycles in a discrete-time epidemic model", *Journal of Mathematical Biology* (2024), Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B, <https://doi.org/10.1007/s00285-024-02074-z> (PMC11006791).
