# Full conditional law of a scale under the compressive hyperprior

Take the [compressive hyperprior](compressive-hyperprior-for-signature-number-selection.md) with $J \ge 1$ samples, $K$ candidate processes and parameters $\alpha_0, a, J_0, \varepsilon > 0$, so that $a_0 = J_0 a + 1$ and $b_0 = \varepsilon(a_0 - 1)$. Let $X$ be counts and $\xi \in [0, 1]$ a power such that the normalizing constant $Z_\xi(X)$ of the [power posterior](power-posterior-for-poisson-nmf.md) lies in $(0, \infty)$. Then, under the power posterior, a version of the conditional law of $\mu_k$ given the loadings $L$, the signatures $R$ and the other scales $\mu_{-k}$ is

$$\mathrm{InvGamma}\Big(a_0 + J a,\; b_0 + a \sum_{j=1}^J L_{jk}\Big),$$

and its mean is

$$\mathbb E[\mu_k \mid L, R, \mu_{-k}, X] = \frac{J_0}{J_0 + J}\, \varepsilon + \frac{J}{J_0 + J}\Big(\frac1J \sum_{j=1}^J L_{jk}\Big).$$

The mean of $\mu_k$ under the prior is $\varepsilon$. So the conditional mean is a convex combination of the prior mean and the average loading of process $k$, with weight $J_0/(J_0 + J)$ on the prior mean.

## Depends on

- [Compressive hyperprior for signature-number selection](compressive-hyperprior-for-signature-number-selection.md)
- [Power posterior for Poisson NMF](power-posterior-for-poisson-nmf.md)
- [Inverse-gamma law](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/inv-gamma-measure.md)

## Proof depends on

None.

## Proof sketch

(outline; not compared with the source's proof)

As a function of $\mu_k$, the gamma density of $L_{jk}$ is proportional to $\mu_k^{-a} e^{-a L_{jk}/\mu_k}$, so the $J$ loadings multiply the inverse-gamma prior $\mu_k^{-a_0 - 1} e^{-b_0/\mu_k}$ into an inverse-gamma with shape $a_0 + Ja$ and scale $b_0 + a\sum_j L_{jk}$. Its mean is

$$\frac{b_0 + a\sum_j L_{jk}}{a_0 + Ja - 1} = \frac{\varepsilon J_0 a + a\sum_j L_{jk}}{a(J_0 + J)},$$

which is the displayed formula; the prior mean is $b_0/(a_0 - 1) = \varepsilon$.

## Remarks

These remarks are not part of the formal statement. The prior is meant to remove the processes that the data do not need, and to shrink active processes only mildly. A fixed $J_0$ gives a fixed-strength prior, while $J_0 = J$ makes the penalty grow with the data; this choice is meant to give sparsity also for large $J$.

## Sources

- C. Xue, J. W. Miller, S. L. Carter and J. H. Huggins, "Robust discovery of mutational signatures using power posteriors", PLoS Computational Biology 22 (2026), e1014372, Methods ("Model and sparsity-inducing prior", Eqs. (3)–(5) and the full-conditional mean of $\mu_k$), <https://doi.org/10.1371/journal.pcbi.1014372>, PMCID PMC13274926.
