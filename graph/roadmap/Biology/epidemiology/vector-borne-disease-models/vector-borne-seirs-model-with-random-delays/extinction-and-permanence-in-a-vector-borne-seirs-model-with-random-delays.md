# Extinction in a vector-borne SEIRS model with random delays

Consider the vector-borne SEIRS model with random delays: natural death rate $\mu > 0$ of the hosts, host birth rate $B = \mu$, disease death rate $d \ge 0$, recovery rate $\alpha \ge 0$, vector death rate $\mu_v \ge 0$, effective contact rate $\beta > 0$, initial time $t_0 \ge 0$, an incubation period $T_1$ in the vector with density $f_{T_1}$ on $[t_0, h_1]$, an incubation period $T_2$ in the host with density $f_{T_2}$ on $[t_0, h_2]$, an immunity period $T_3$ with density $f_{T_3}$ on $(t_0, \infty)$, and an incidence function $G$. See [Positive solution of the vector-borne SEIRS model with random delays](positive-solution-of-the-vector-borne-seirs-model-with-random-delays.md) for the equations, the conditions on the densities and the definition of a positive solution, and [Incidence function of the vector-borne SEIRS model](incidence-function-of-the-vector-borne-seirs-model.md) for the conditions on $G$.

Define the constant-delay basic reproduction number $R_0^*$ and the number $P$ by

$$R_0^* = \frac{\beta}{\mu + d + \alpha}, \qquad P = \int_{t_0}^{h_2}\int_{t_0}^{h_1} e^{-\mu_v s - \mu u}f_{T_1}(s)f_{T_2}(u)\,ds\,du,$$

and suppose that either $R_0^* < 1$, or $R_0^* \ge 1$ and $P < 1/R_0^*$.

Then every positive solution $(S, E, I, R)$ satisfies $\limsup_{t\to\infty}\frac1t\log I(t) < -\lambda$ for some $\lambda > 0$, and $I(t) \to 0$ as $t \to \infty$.

See [Exponential rate of the infectious hosts in the vector-borne SEIRS model](exponential-rate-of-the-infectious-hosts-in-the-vector-borne-seirs-model.md) for a bound on $\limsup_{t\to\infty}\frac1t\log I(t)$ without a condition on $R_0^*$, [Mean of the susceptible hosts under extinction in the vector-borne SEIRS model](mean-of-the-susceptible-hosts-under-extinction-in-the-vector-borne-seirs-model.md) for $S$, and [Stability of the disease-free equilibrium of the vector-borne SEIRS model](stability-of-the-disease-free-equilibrium-of-the-vector-borne-seirs-model.md).

## Remarks

The source's claims beyond the statement above. The number $P$ lies in $(0,1]$; see [Range of the expected survival probability in the vector-borne SEIRS model](range-of-the-expected-survival-probability-in-the-vector-borne-seirs-model.md). It is the expected value of $e^{-(\mu_v T_1 + \mu T_2)}$ if $T_1$ and $T_2$ are independent, and is called the expected survival probability rate (ESPR) of the parasite over its life cycle (not read; unverified). A large basic reproduction number does not by itself sustain transmission: if $P < 1/R_0^*$, the infection still dies out.

## Proof sketch

(outline; not compared with the source's proof)

Since $P \le 1$, both conditions make $\beta P - (\mu + d + \alpha)$ negative. Then the number $\lambda^*$ of the page [Exponential rate of the infectious hosts in the vector-borne SEIRS model](exponential-rate-of-the-infectious-hosts-in-the-vector-borne-seirs-model.md) is negative, and it is an upper bound for $\limsup_{t\to\infty}\frac1t\log I(t)$.

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Section 2 (model and Assumption 2.1, Definition 2.1), Theorems 3.1–3.3, Lemma 4.1 and Theorem 4.1 (extinction), Theorems 5.1–5.2, Lemma 6.1 and Theorem 6.1 (permanence), <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; locators above refer to the arXiv version.
