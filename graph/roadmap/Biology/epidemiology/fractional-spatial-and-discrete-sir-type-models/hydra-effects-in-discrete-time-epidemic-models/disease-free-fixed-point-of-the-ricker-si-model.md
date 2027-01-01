# Disease-free fixed point of the Ricker SI model

Let $r > 0$ be the maximal per-capita growth, $b > 0$ the density dependence and $0 < d < 1$ the probability of natural death in a generation. Without disease, the host population of the Ricker SI model follows

$$\bar S_{t+1} = r\bar S_t e^{-b\bar S_t} + (1 - d)\bar S_t.$$

A number $S > 0$ is a fixed point of this system if and only if

$$S = \frac1b \ln\frac rd.$$

In particular, the system has a positive fixed point if and only if $r > d$.

See [Endemic fixed point of the Ricker SI model](endemic-fixed-point-of-the-ricker-si-model.md) for the system with disease.

## Remarks

The source's claims beyond the statement above. The disease-free fixed point is $\bar S^* = \frac1b \ln\frac rd$ (for $r > d$). This holds for $d = 1$ and $r > 1$ as well: the equation is then $S = rSe^{-bS}$.

## Sources

- L. F. Strube, S. Elgart, L. M. Childs, "Infection-induced increases to population size during cycles in a discrete-time epidemic model", *Journal of Mathematical Biology* (2024), Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B, <https://doi.org/10.1007/s00285-024-02074-z> (PMC11006791).
