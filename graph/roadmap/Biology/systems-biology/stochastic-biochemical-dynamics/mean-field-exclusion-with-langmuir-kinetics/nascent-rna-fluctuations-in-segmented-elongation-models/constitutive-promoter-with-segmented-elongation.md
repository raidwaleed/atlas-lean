# A constitutive promoter with segmented elongation gives independent Poisson counts

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md), fix $s_u, k, d_m > 0$ and $r, d \ge 0$, and put $\mu = k/(k + d)$. For $s_b > 0$ let $\pi_{s_b}$ be the stationary law of $(n_0, n_1, \dots, n_L, n)$. As $s_b \to 0$ with the other parameters fixed, the laws $\pi_{s_b}$ converge to the law under which $n_0 = 1$, the counts $n_1, \dots, n_L, n$ are independent, and

$$n_i \sim \mathrm{Poisson}\Big(\frac rk\,\mu^i\Big) \quad (i = 1, \dots, L), \qquad n \sim \mathrm{Poisson}\Big(\frac r{d_m}\,\mu^L\Big).$$

So a constitutive promoter, one that is never switched off, gives independent Poisson counts.

## Depends on

- [The telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md)

## Proof depends on

None.

## Expansion

This page is provisional: the limit is not proved. A good expansion separates

- the existence and uniqueness of the stationary law $\pi_{s_b}$;
- the endpoint $s_b = 0$, where the product of these Poisson laws satisfies the stationary master equation of the counts;
- the convergence of $\pi_{s_b}$ as $s_b \to 0$, which the endpoint alone does not give.

For the last step, given the past of the promoter, the polymerases and the mature RNAs move independently, so the counts are independent Poisson variables whose means are integrals over the times at which the promoter was on. The fraction of the time at which it is off is $s_b/(s_u + s_b)$, which tends to $0$.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2, Propositions 1 and 2, Equations (2)–(8), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
