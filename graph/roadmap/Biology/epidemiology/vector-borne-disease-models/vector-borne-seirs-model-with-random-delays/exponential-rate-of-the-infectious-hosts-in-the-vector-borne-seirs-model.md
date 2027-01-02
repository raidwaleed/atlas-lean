# Exponential rate of the infectious hosts in the vector-borne SEIRS model

Consider the vector-borne SEIRS model with random delays: natural death rate $\mu > 0$ of the hosts, host birth rate $B = \mu$, disease death rate $d \ge 0$, recovery rate $\alpha \ge 0$, vector death rate $\mu_v \ge 0$, effective contact rate $\beta > 0$, initial time $t_0 \ge 0$, an incubation period $T_1$ in the vector with density $f_{T_1}$ on $[t_0, h_1]$, an incubation period $T_2$ in the host with density $f_{T_2}$ on $[t_0, h_2]$, an immunity period $T_3$ with density $f_{T_3}$ on $(t_0, \infty)$, and an incidence function $G$. See [Positive solution of the vector-borne SEIRS model with random delays](positive-solution-of-the-vector-borne-seirs-model-with-random-delays.md) for the equations, the conditions on the densities and the definition of a positive solution, and [Incidence function of the vector-borne SEIRS model](incidence-function-of-the-vector-borne-seirs-model.md) for the conditions on $G$.

Let $\lambda^*$ be the unique real root of

$$\lambda + \mu + d + \alpha = \beta\int_{t_0}^{h_2}\int_{t_0}^{h_1} e^{-(\mu_v + \lambda)s - (\mu + \lambda)u}f_{T_1}(s)f_{T_2}(u)\,ds\,du.$$

Every positive solution $(S, E, I, R)$ satisfies

$$\limsup_{t\to\infty}\frac{1}{t}\log I(t) \le \lambda^*.$$

See [Extinction in a vector-borne SEIRS model with random delays](extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md) for conditions under which $I(t) \to 0$.

## Remarks

Let $P$ be the double integral above at $\lambda = 0$, and let $R_0^* = \beta/(\mu + d + \alpha)$. If $R_0^* P \ge 1$, then every positive solution also satisfies

$$\limsup_{t\to\infty}\frac{1}{t}\log I(t) \le \beta\,\frac{B}{\mu}\,P - (\mu + d + \alpha) = (\mu + d + \alpha)(R_0^* P - 1),$$

since then $\lambda^* \ge 0$, so the double integral at $\lambda = \lambda^*$ is at most $P$. For $R_0^* P < 1$ this bound can fail. This is not part of the formal statement.

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Section 2 (model and Assumption 2.1, Definition 2.1), Lemma 4.1 and Theorem 4.1 (extinction) (not read; unverified), <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; locators above refer to the arXiv version. The bound by $\lambda^*$ is derived here; it takes the place of another bound that was credited to the source.
