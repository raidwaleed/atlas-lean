# Positive solution of the vector-borne SEIRS model with random delays

**Parameters.** Let $\mu > 0$ be the natural death rate of the hosts, $B = \mu$ the host birth rate, $d \ge 0$ the disease death rate, $\alpha \ge 0$ the recovery rate, $\mu_v \ge 0$ the vector death rate and $\beta > 0$ the effective contact rate. Let $t_0 \ge 0$ and $h_1, h_2 \ge t_0$. Let $f_{T_1}$ on $[t_0, h_1]$, $f_{T_2}$ on $[t_0, h_2]$ and $f_{T_3}$ on $(t_0, \infty)$ be nonnegative integrable functions with integral $1$, the densities of the incubation period $T_1$ in the vector, of the incubation period $T_2$ in the host and of the immunity period $T_3$. Let $G : \mathbb{R} \to \mathbb{R}$ be a function.

**Solutions.** Functions $S, E, I, R : \mathbb{R} \to \mathbb{R}$, for the susceptible, exposed, infectious and recovered hosts, are called a *solution* of the vector-borne SEIRS model with random delays if they are continuous, $I$ is bounded on $(-\infty, t_0]$, and at every $t \ge t_0$ they have the right derivatives

$$\frac{dS}{dt} = B - \beta S(t)\int_{t_0}^{h_1} f_{T_1}(s)e^{-\mu_v s}G(I(t-s))\,ds - \mu S(t) + \alpha\int_{t_0}^{\infty} f_{T_3}(r)e^{-\mu r}I(t-r)\,dr,$$

$$\frac{dE}{dt} = \beta S(t)\int_{t_0}^{h_1} f_{T_1}(s)e^{-\mu_v s}G(I(t-s))\,ds - \mu E(t) - \beta\int_{t_0}^{h_2}\int_{t_0}^{h_1} f_{T_2}(u)f_{T_1}(s)e^{-\mu_v s-\mu u}S(t-u)G(I(t-s-u))\,ds\,du,$$

$$\frac{dI}{dt} = \beta\int_{t_0}^{h_2}\int_{t_0}^{h_1} f_{T_2}(u)f_{T_1}(s)e^{-\mu_v s-\mu u}S(t-u)G(I(t-s-u))\,ds\,du - (\mu+d+\alpha)I(t),$$

$$\frac{dR}{dt} = \alpha I(t) - \mu R(t) - \alpha\int_{t_0}^{\infty} f_{T_3}(r)e^{-\mu r}I(t-r)\,dr.$$

The values for $t < t_0$ form the initial history. An integral whose integrand is not integrable is read as $0$.

A solution $(S, E, I, R)$ is called *positive* if $S(t) > 0$ and $I(t) > 0$ for every real $t$, and $E(t) > 0$ and $R(t) > 0$ for every $t \ge t_0$.

See [Incidence function of the vector-borne SEIRS model](incidence-function-of-the-vector-borne-seirs-model.md) for the conditions on $G$ in the results on this model.

## Remarks

The source's claims beyond the statement above. The model is dimensionless and only the host compartments $S, E, I, R$ are tracked; the infectious vector population at time $t$ is taken proportional to the infectious host population one vector incubation period earlier (not read; unverified).

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Section 2 (model and Assumption 2.1, Definition 2.1), <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; locators above refer to the arXiv version.
