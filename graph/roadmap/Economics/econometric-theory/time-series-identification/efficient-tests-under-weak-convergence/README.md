# Efficient tests under a weak convergence assumption

In the setting of these pages, suppose that the researcher is willing to entertain every model under which a statistic $X_T$ computed from the data converges weakly to a law $P(\theta)$, and that a test is required to have asymptotic null rejection probability at most $\alpha$ under all these models. Take a test of the limiting problem that has the greatest weighted average power among the tests of level $\alpha$ there and that is continuous almost everywhere under the limiting laws. Applied to $X_T$, it is asymptotically efficient: no test that is valid in this sense has higher asymptotic weighted average power under any of these models. The theorem also allows further constraints on the power and the moments of the tests. Then the limiting test is one that has the greatest weighted average power among the tests of level $\alpha$ that satisfy them, and no test that is valid and satisfies their asymptotic forms has higher asymptotic weighted average power.

## Idea

Plugging $X_T$ into an almost everywhere continuous limiting test transfers its level and power by the continuous mapping theorem. For the converse, let the limiting laws be mutually equivalent, as in the setting of these pages. Then any distribution of the data under an alternative can be tilted into a distribution under which $X_T$ converges to a null limit: the weight is a bounded continuous function of $X_T$, and as $T$ grows these functions approach the likelihood ratio of the limiting laws in the mean, slowly enough. A test valid for all models must control size under the tilted distribution, and then it can do asymptotically no better than the Neyman–Pearson test between the two limiting laws. When the null and the alternative are one law each and the level is the only constraint, this is the limiting test. In general these bounds for single pairs of laws are not enough, and the theorem needs a further argument. The functional central limit theorem for a unit root test, for example, makes the point-optimal test of Elliott, Rothenberg and Stock efficient without assuming Gaussian disturbances.

## Statements

- [Asymptotic efficiency of plug-in limiting tests](efficiency-of-plug-in-limiting-tests.md)
- [Setting for tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md)
- [Level of a test in the limiting problem](level-of-a-test-in-the-limiting-problem.md)
- [Weighted average power in the limiting problem](weighted-average-power-in-the-limiting-problem.md)
- [Models under which the statistic converges weakly](models-under-which-the-statistic-converges-weakly.md)
- [Tests of asymptotic level under a weak convergence assumption](tests-of-asymptotic-level-under-weak-convergence.md)
- [Weighted average power in the sample problem](weighted-average-power-in-the-sample-problem.md)
- [Power and moment constraints on tests under a weak convergence assumption](power-and-moment-constraints-under-weak-convergence.md)
- [The plug-in efficient limiting test keeps its limiting properties](plug-in-limiting-tests-keep-their-limiting-properties.md)

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>, Sections 2.1–2.4 and the Appendix.
