# Stationary law of segmented elongation as the inactivation rate vanishes

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, fix $s_u, k, d_m > 0$ and $r, d \ge 0$, and put $\mu = k/(k + d)$. For $s_b > 0$ let $\pi_{s_b}$ be the [stationary law](stationary-law-of-the-telegraph-model-with-segmented-elongation.md) of $(n_0, n_1, \dots, n_L, n)$. As $s_b \to 0$ with the other parameters fixed, the laws $\pi_{s_b}$ converge weakly to the law under which $n_0 = 1$, the counts $n_1, \dots, n_L, n$ are independent, and

$$n_i \sim \mathrm{Poisson}\Big(\frac rk\,\mu^i\Big) \quad (i = 1, \dots, L), \qquad n \sim \mathrm{Poisson}\Big(\frac r{d_m}\,\mu^L\Big).$$

See [Uniqueness of the stationary law of a constitutive promoter with segmented elongation](uniqueness-of-the-stationary-law-of-a-constitutive-promoter.md) and [Product of Poisson laws for a constitutive promoter with segmented elongation](product-of-poisson-laws-for-a-constitutive-promoter-with-segmented-elongation.md).

## Depends on

- [The telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md)
- [Stationary law of the telegraph model with segmented elongation](stationary-law-of-the-telegraph-model-with-segmented-elongation.md)

## Proof depends on

- [Mixed binomial process is a Poisson process](../../../../../Probability/point-processes/poisson-point-processes/map-apply-pi.md): the counts of a Poisson point process in disjoint sets.

## Expansion

Given the past of the promoter, the polymerases and the mature RNAs move independently, so the counts are independent Poisson variables whose means are integrals over the times at which the promoter was on. The fraction of the time at which it is off is $s_b/(s_u + s_b)$, which tends to $0$.

The proof compares the means of the counts, given a stationary path of the promoter, with the means for a promoter that is always on. A good expansion states the law of the counts given the path of the promoter on a page of its own.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2.2, constitutive limit following Equation (9) (not read; unverified), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674). The convergence of the laws and its proof are derived here.
