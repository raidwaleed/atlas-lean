# Weighted average power in the sample problem

In the [setting for tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md), let $w$ be a probability measure on $\Theta_1$, with its Borel σ-algebra, let $m$ be a [model](models-under-which-the-statistic-converges-weakly.md) with laws $F_T(m, \theta)$ of the data, and let $(\varphi_T)$ be a [test in the sample problem](tests-of-asymptotic-level-under-weak-convergence.md). The *weighted average power* of $(\varphi_T)$ in the model $m$ at the sample size $T$ is

$$
\mathrm{WAP}_T(\varphi_T, m) = \int_{\Theta_1} \Bigl(\int \varphi_T\, dF_T(m, \theta)\Bigr) dw(\theta).
$$

See also [Weighted average power in the limiting problem](weighted-average-power-in-the-limiting-problem.md).

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.3 ($\mathrm{WAP}_T$).
