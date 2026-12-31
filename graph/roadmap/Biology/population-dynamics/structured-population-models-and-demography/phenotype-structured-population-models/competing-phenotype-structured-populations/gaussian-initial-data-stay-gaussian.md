# Solutions with Gaussian initial data stay Gaussian

In the [phenotype-structured model of two competing populations](gaussian-profiles-solve-the-phenotype-structured-model.md), take rates $\beta_1, \beta_2 > 0$ of spontaneous phenotypic variation, competition rate $d > 0$, maximal proliferation rate $\gamma > 0$ and a nutrient level $S \ge 0$, and suppose that each initial density $n_i(\cdot, 0)$ is a Gaussian profile with mass $\rho_i(0) > 0$, mean $\mu_i(0)$ and inverse variance $v_i(0) > 0$. Assume moreover:

1. the system of ordinary differential equations of [Gaussian profiles solve the phenotype-structured model](gaussian-profiles-solve-the-phenotype-structured-model.md), for both populations, has a solution $(\rho_i, \mu_i, v_i)_{i = 1, 2}$ with these initial values, differentiable and satisfying the system at every $t \ge 0$ (one-sided at $0$), with $v_i(t) > 0$;
2. the model with these initial densities has at most one solution in a class of functions that contains the Gaussian profiles $n_i(x, t) = G_{\rho_i(t), \mu_i(t), v_i(t)}(x)$.

Then the solution $n_i(\cdot, t)$ in that class is, for every $t \ge 0$, the Gaussian profile with mass $\rho_i(t)$, mean $\mu_i(t)$ and inverse variance $v_i(t)$.

Assumption 1 does not follow from $S \ge 0$ alone. If $S$ jumps from $0$ to $1$ at $t = 1$, then $\varphi$ jumps from $1$ to $1/2$; with $\gamma = \beta_1 = v_1(0) = 1$, $v_1$ stays equal to $1$ and $\mu_1' = 2(\varphi - \mu_1)$ would have different one-sided limits at $t = 1$, which no derivative has, so assumption 1 fails.

## Depends on

- [Gaussian profiles solve the phenotype-structured model](gaussian-profiles-solve-the-phenotype-structured-model.md)

## Proof depends on

- [Gaussian profiles solve the phenotype-structured model](gaussian-profiles-solve-the-phenotype-structured-model.md)

## Expansion

- Fix, from the source, regularity conditions on $S$ (such as Lipschitz continuity) under which the reduced system has a global solution with $v_i > 0$, giving assumption 1.
- Fix, from the source, the class of solutions of the model in which uniqueness holds, and prove it, giving assumption 2; with both, the Gaussian solutions given by the linked page are the solutions. The identity of the linked page at one time is neither an existence nor a uniqueness theorem.

## Sources

- A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini, T. Lorenzi, "Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating environments", Journal of Mathematical Biology 80 (2020) 775–807, <https://doi.org/10.1007/s00285-019-01441-5>, Section 2, Proposition 1, (12)–(17) (not read; unverified).
