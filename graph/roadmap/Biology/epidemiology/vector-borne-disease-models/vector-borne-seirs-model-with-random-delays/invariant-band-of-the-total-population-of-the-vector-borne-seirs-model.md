# Invariant band of the total population of the vector-borne SEIRS model

Consider the vector-borne SEIRS model with random delays: natural death rate $\mu > 0$ of the hosts, host birth rate $B = \mu$, disease death rate $d \ge 0$, recovery rate $\alpha \ge 0$, vector death rate $\mu_v \ge 0$, effective contact rate $\beta > 0$, initial time $t_0 \ge 0$, an incubation period $T_1$ in the vector with density $f_{T_1}$ on $[t_0, h_1]$, an incubation period $T_2$ in the host with density $f_{T_2}$ on $[t_0, h_2]$, an immunity period $T_3$ with density $f_{T_3}$ on $(t_0, \infty)$, and a function $G : \mathbb{R} \to \mathbb{R}$. See [Positive solution of the vector-borne SEIRS model with random delays](positive-solution-of-the-vector-borne-seirs-model-with-random-delays.md) for the equations, the conditions on the densities and the definition of a positive solution.

Let $(S, E, I, R)$ be a positive solution with total population $N = S + E + I + R$. If

$$\frac{B}{\mu + d} \le N(t_1) \le \frac{B}{\mu}$$

at some time $t_1 \ge t_0$, then $B/(\mu + d) \le N(t) \le B/\mu$ for every $t \ge t_1$.

See [Upper bound for the total population of the vector-borne SEIRS model](upper-bound-for-the-total-population-of-the-vector-borne-seirs-model.md) for the limit superior of $N(t)$.

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Section 2 (model and Assumption 2.1, Definition 2.1), Theorems 3.1–3.3, <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; locators above refer to the arXiv version.
