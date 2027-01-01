# Compressive hyperprior for signature-number selection

Consider the Poisson NMF model of the [power posterior for Poisson NMF](power-posterior-for-poisson-nmf.md) with a finite number $J$ of samples, $K$ candidate processes and $I \ge 1$ mutation types, with loadings $L = (L_{jk})$, $L_{jk} \ge 0$, and signatures $R_1, \dots, R_K$, which are probability vectors over the mutation types. Let $\alpha_0, a, J_0, \varepsilon > 0$ and put

$$a_0 = J_0 a + 1, \qquad b_0 = \varepsilon(a_0 - 1).$$

The compressive hyperprior is the prior law of $L$, $R$ and additional scales $\mu_1, \dots, \mu_K$ given by

$$R_k \sim \mathrm{Dirichlet}(\alpha_0, \dots, \alpha_0), \qquad L_{jk} \mid R, \mu \sim \mathrm{Gamma}(a,\, a/\mu_k), \qquad \mu_k \sim \mathrm{InvGamma}(a_0, b_0),$$

where the signatures and the scales are independent and, given them, the loadings are independent. Here $\mathrm{Gamma}(a, b)$ has shape $a$ and rate $b$, that is, density $g_{a, b}(x) = b^a x^{a - 1} e^{-bx}/\Gamma(a)$ for $x \ge 0$, where $0^{a - 1}$ is $1$ if $a = 1$ and $0$ otherwise, and $0$ for $x < 0$, and $\mathrm{InvGamma}(a_0, b_0)$ is the [law of $1/G$](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/inv-gamma-measure.md) for $G \sim \mathrm{Gamma}(a_0, b_0)$.

In the form that the power posterior uses, the parameter is $\theta = (L, R, \mu)$. The reference measure $\nu$ is the product of Lebesgue measure on the loadings $L \in [0, \infty)^{J \times K}$, the [Dirichlet laws](../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/dirichlet-measure.md) of the signatures and the inverse-gamma laws of the scales, and the prior density with respect to $\nu$ is, for scales $\mu_k > 0$,

$$\pi_0(L, R, \mu) = \prod_{j = 1}^J \prod_{k = 1}^K g_{a,\, a/\mu_k}(L_{jk}).$$

With $\nu$ and $\pi_0$, the compressive hyperprior gives for all counts $X$ and every power $\xi \in [0, 1]$ the power posterior density of the Poisson NMF model.

See [Full conditional law of a scale under the compressive hyperprior](full-conditional-of-a-scale-under-the-compressive-hyperprior.md) for the way in which the prior shrinks the scales.

## Remarks

These remarks are not part of the definition. The number $J_0$ acts as a pseudo-sample size, and $\varepsilon$ is meant to be small. The number of active signatures (for instance those with $\mu_k$ above $2\varepsilon$) is found from the posterior, with $K$ only an upper bound. With $\alpha_0 = 1/2$ the Dirichlet prior is the Jeffreys prior for a multinomial, and with $a = 1/2$ the conditional variance of $L_{jk}$ is $\mu_k^2/a = 2\mu_k^2$; the conditional mean is $\mu_k$.

## Sources

- C. Xue, J. W. Miller, S. L. Carter and J. H. Huggins, "Robust discovery of mutational signatures using power posteriors", PLoS Computational Biology 22 (2026), e1014372, Methods ("Model and sparsity-inducing prior", Eqs. (3)–(5)), <https://doi.org/10.1371/journal.pcbi.1014372>, PMCID PMC13274926.
