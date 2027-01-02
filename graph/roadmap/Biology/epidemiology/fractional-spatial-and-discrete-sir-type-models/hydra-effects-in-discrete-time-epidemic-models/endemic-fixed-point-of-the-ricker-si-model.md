# Endemic fixed point of the Ricker SI model

Let $r > 0$ be the maximal per-capita growth, $b > 0$ the density dependence, $0 < d < 1$ the probability of natural death in a generation and $\beta > 0$ the transmission coefficient. Infected hosts have relative fecundity $w$ and extra mortality probability $\mu$; the intended range of both is $[0, 1]$, and the definition makes sense for all real $w$ and $\mu$. The Ricker SI model is the system

$$S_{t+1} = r(S_t + wI_t)e^{-b(S_t + wI_t)} + (1 - d)S_t e^{-\beta I_t},$$

$$I_{t+1} = (1 - d)S_t\bigl(1 - e^{-\beta I_t}\bigr) + (1 - d)(1 - \mu)I_t$$

for the numbers $S_t$ of susceptible and $I_t$ of infected hosts in generation $t$.

A pair $(S^*, I^*)$ of real numbers is called an *endemic fixed point* of the model if it is a fixed point of this system, that is,

$$S^* = r(S^* + wI^*)e^{-b(S^* + wI^*)} + (1 - d)S^* e^{-\beta I^*},$$

$$I^* = (1 - d)S^*\bigl(1 - e^{-\beta I^*}\bigr) + (1 - d)(1 - \mu)I^*,$$

and $I^* > 0$.

See [Existence of an endemic fixed point in the Ricker SI model](existence-of-an-endemic-fixed-point-in-the-ricker-si-model.md), [Uniqueness of the endemic fixed point in the Ricker SI model](uniqueness-of-the-endemic-fixed-point-in-the-ricker-si-model.md) and [Infection-induced hydra effect in a Ricker SI model](infection-induced-hydra-effect-in-a-ricker-si-model.md).

## Remarks

The source's claims beyond the statement above. Hosts reproduce with Ricker growth $g(x) = r x e^{-bx}$, survive each generation with probability $1 - d$, and susceptibles escape infection with probability $e^{-\beta I}$. The total population is $T = S + I$.

## Sources

- L. F. Strube, S. Elgart, L. M. Childs, "Infection-induced increases to population size during cycles in a discrete-time epidemic model", *Journal of Mathematical Biology* (2024), Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B, <https://doi.org/10.1007/s00285-024-02074-z> (PMC11006791).
