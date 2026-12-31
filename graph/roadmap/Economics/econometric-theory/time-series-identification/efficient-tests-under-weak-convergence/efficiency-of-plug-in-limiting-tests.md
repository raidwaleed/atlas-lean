# Efficient limiting tests are asymptotically efficient among tests valid under the weak convergence assumption

In the setting of [tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md), let $\varphi^*_S : S \to [0, 1]$ be a [level-$\alpha$ test in the limiting problem](level-of-a-test-in-the-limiting-problem.md) that maximizes [weighted average power](weighted-average-power-in-the-limiting-problem.md) $\mathrm{WAP}$ subject to [(5) and (6)](power-and-moment-constraints-under-weak-convergence.md), suppose $\varphi^*_S$ is continuous at $\mu_P$-almost every point, and put $\hat\varphi^*_T = \varphi^*_S \circ h_T$.

**Theorem.**

1. $\hat\varphi^*_T$ satisfies [(8)](tests-of-asymptotic-level-under-weak-convergence.md), [(10) and (11)](power-and-moment-constraints-under-weak-convergence.md), and

    $$
    \lim_{T} \mathrm{WAP}_T(\hat\varphi^*_T, m) = \mathrm{WAP}(\varphi^*_S)
    $$

    for every [$m \in \mathcal M$](models-under-which-the-statistic-converges-weakly.md).

2. For every test $\varphi_T$ satisfying (8), (10) and (11),

    $$
    \limsup_{T} \mathrm{WAP}_T(\varphi_T, m) \le \mathrm{WAP}(\varphi^*_S)
    $$

    for every $m \in \mathcal M$.


Part 1 is [proved on its own page](plug-in-limiting-tests-keep-their-limiting-properties.md).

## Depends on

- [Setting for tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md)
- [Level of a test in the limiting problem](level-of-a-test-in-the-limiting-problem.md)
- [Weighted average power in the limiting problem](weighted-average-power-in-the-limiting-problem.md)
- [Models under which the statistic converges weakly](models-under-which-the-statistic-converges-weakly.md)
- [Tests of asymptotic level under a weak convergence assumption](tests-of-asymptotic-level-under-weak-convergence.md)
- [Weighted average power in the sample problem](weighted-average-power-in-the-sample-problem.md)
- [Power and moment constraints on tests under a weak convergence assumption](power-and-moment-constraints-under-weak-convergence.md)
- [The plug-in efficient limiting test keeps its limiting properties](plug-in-limiting-tests-keep-their-limiting-properties.md)

## Proof depends on

- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.4, Theorem 1 and the heuristic proof that follows it; Appendix, proof of Theorem 1.
