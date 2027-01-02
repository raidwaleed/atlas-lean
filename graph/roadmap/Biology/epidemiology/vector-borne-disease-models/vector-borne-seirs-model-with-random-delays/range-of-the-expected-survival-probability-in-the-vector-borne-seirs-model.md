# Range of the expected survival probability in the vector-borne SEIRS model

Let $\mu > 0$ be the natural death rate of the hosts, $\mu_v \ge 0$ the vector death rate, $t_0 \ge 0$ and $h_1, h_2 \ge t_0$. Let $f_{T_1}$ on $[t_0, h_1]$ and $f_{T_2}$ on $[t_0, h_2]$ be nonnegative integrable functions with integral $1$, the densities of the incubation period $T_1$ in the vector and of the incubation period $T_2$ in the host. Then

$$0 < \int_{t_0}^{h_2}\int_{t_0}^{h_1} e^{-\mu_v s - \mu u}f_{T_1}(s)f_{T_2}(u)\,ds\,du \le 1.$$

This integral is the number $P$ of the page on extinction.

See [Extinction in a vector-borne SEIRS model with random delays](extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md).

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Section 2 and Theorem 4.1 (not read; unverified), <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; locators above refer to the arXiv version.
