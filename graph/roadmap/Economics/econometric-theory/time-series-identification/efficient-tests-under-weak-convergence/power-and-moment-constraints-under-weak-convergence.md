# Power and moment constraints on tests under a weak convergence assumption

In the [setting for tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md), let $\alpha$ be a real number, let $\pi_0 : \Theta_1 \to \mathbb R$ be a function, let $\bar\Theta_0 \subseteq \Theta_0$, and let $\mathcal F_S$ be a set of bounded measurable functions $f_S : S \to \mathbb R$ that are continuous at $\mu_P$-almost every point.

For a [test $\varphi_S$ in the limiting problem](level-of-a-test-in-the-limiting-problem.md) two constraints are

- (5) $\int \varphi_S\, dP(\theta) \ge \pi_0(\theta)$ for all $\theta \in \Theta_1$;
- (6) $\int (\varphi_S - \alpha) f_S\, dP(\theta) = 0$ for all $\theta \in \bar\Theta_0$ and $f_S \in \mathcal F_S$.

Let $\mathcal M$ be the class of [models under which the statistic converges weakly](models-under-which-the-statistic-converges-weakly.md). For a [test $(\varphi_T)$ in the sample problem](tests-of-asymptotic-level-under-weak-convergence.md) the asymptotic analogues of (5) and (6) are, for every $m \in \mathcal M$:

- (10) $\liminf_{T \to \infty} \int \varphi_T\, dF_T(m, \theta) \ge \pi_0(\theta)$ for all $\theta \in \Theta_1$;
- (11)

    $$
    \lim_{T \to \infty} \int (\varphi_T - \alpha)(f_S \circ h_T)\, dF_T(m, \theta) = 0
    $$

    for all $\theta \in \bar\Theta_0$ and $f_S \in \mathcal F_S$.

With $\pi_0 = 0$ and $\mathcal F_S = \{0\}$ these constraints do not bind.

For a test of level $\alpha$, taking $\pi_0(\theta) = \alpha$ throughout the alternative gives unbiasedness in (5), and for a test in $\mathcal C$ it gives its asymptotic counterpart in (10). With $\mathcal F_S = \{1\}$, (6) requires rejection probability $\alpha$ throughout $\bar\Theta_0$ (similarity), while (11) requires convergence to $\alpha$ there for every model in $\mathcal M$.

## Depends on

- [Setting for tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md)
- [Level of a test in the limiting problem](level-of-a-test-in-the-limiting-problem.md)
- [Models under which the statistic converges weakly](models-under-which-the-statistic-converges-weakly.md)
- [Tests of asymptotic level under a weak convergence assumption](tests-of-asymptotic-level-under-weak-convergence.md)

## Proof depends on

None.

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.2 (constraints (5)–(6)) and Section 2.4 (constraints (10)–(11)).
