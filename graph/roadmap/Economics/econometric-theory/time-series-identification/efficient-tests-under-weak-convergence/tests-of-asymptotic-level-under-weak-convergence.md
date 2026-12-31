# Tests of asymptotic level under a weak convergence assumption

In the [setting for tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md), let $\alpha$ be a real number and let $\mathcal M$ be the class of [models under which the statistic converges weakly](models-under-which-the-statistic-converges-weakly.md). A test in the sample problem is a sequence of measurable functions $\varphi_T : \mathbb R^{nT} \to [0, 1]$, one for each sample size $T$. The class $\mathcal C$ consists of the tests $(\varphi_T)$ that satisfy, for every $m \in \mathcal M$ and every $\theta \in \Theta_0$,

- (8)

    $$
    \limsup_{T \to \infty} \int \varphi_T\, dF_T(m, \theta) \le \alpha.
    $$

See also [Weighted average power in the sample problem](weighted-average-power-in-the-sample-problem.md) and [Level of a test in the limiting problem](level-of-a-test-in-the-limiting-problem.md).

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.3 (the constraint (8)).
