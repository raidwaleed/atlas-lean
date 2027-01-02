# Models under which the statistic converges weakly

In the [setting for tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md), a *model* $m$ is a sequence of families $\{F_T(m, \theta) : \theta \in \Theta\}$ of probability measures on the Borel sets of $\mathbb R^{nT}$, one family for each sample size $T$, with $\theta \mapsto F_T(m, \theta)(A)$ measurable for every Borel $A$. Let $P_T(m, \theta)$ be the law of $X_T$ under $F_T(m, \theta)$, that is, the image of $F_T(m, \theta)$ under $h_T$. The class of models under which $X_T$ converges weakly to its limiting law is

$$
\mathcal M = \{ m : P_T(m, \theta) \to P(\theta) \text{ weakly as } T \to \infty, \text{ for every } \theta \in \Theta \}.
$$

See also [Tests of asymptotic level under a weak convergence assumption](tests-of-asymptotic-level-under-weak-convergence.md).

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.1 (model (2)) and Section 2.3 (the class $\mathcal M$ in (7)).
