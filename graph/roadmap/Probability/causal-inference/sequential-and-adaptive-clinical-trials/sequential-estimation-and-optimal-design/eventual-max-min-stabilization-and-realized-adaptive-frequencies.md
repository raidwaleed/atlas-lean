# Eventual max–min stabilization and realized adaptive frequencies

In the adaptive experiment model, assume that for each distinct pair $i,j$ of the $k\ge2$ hypotheses, some experiment $e$ in the finite set $\mathcal E$ has $D_{ij}(e)>0$. Run max–min sampling indefinitely with an arbitrary fixed first experiment distribution independent of the hypothesis. After $n\ge1$ observations, let $\hat i_n$ maximize the history likelihood, breaking ties by a fixed order. Given the history $\mathcal F_n$, draw $U_{n+1}$ from $\lambda_{\hat i_n}$, using a fixed maximizing distribution for each hypothesis and no scheduled exploration rounds.

For each true hypothesis $i$, there are constants $C_i,\gamma_i>0$ such that for every integer $n\ge1$,

$$
\mathbb P_i\{\exists t\ge n:\hat i_t\ne i\}\le C_i e^{-\gamma_i n}.
$$

Almost surely under $i$, the leader equals $i$ from some finite time onward, and simultaneously for all $e\in\mathcal E$,

$$
\lim_{n\to\infty}\frac1n\sum_{t=1}^n\mathbf 1_{\{U_t=e\}}=\lambda_i(e).
$$

This includes experiments with $\lambda_i(e)=0$.

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Max–min information and experiment selection](max-min-experiment-selection.md)

## Proof depends on

- [A likelihood supermartingale penalizing repeated wrong leaders](a-likelihood-supermartingale-penalizing-repeated-wrong-leaders.md): if the leader at $t$ is wrong, some wrong leader has occurred by $t$ with pair count at least $\lceil t/k\rceil-1$. The subtraction accounts for using the preceding leader, including at $t=1$.
- [Azuma's inequality](../../../concentration-inequalities/azuma-s-inequality/azuma-inequality.md): subtract the predictable selection probabilities from the experiment indicators and apply the bound to both signs of their partial sums.
- [First Borel–Cantelli lemma for outer measures](../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): the error probabilities and the deviation probabilities for each positive tolerance are summable. The predictors are eventually constant.

## Sources

The stabilization bound and frequency limits are derived here for the rule without scheduled uniform sampling under pairwise separation.

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §IV.A, pp. 5–6, (13), and Appendix B.2, p. 12, (62) and the definition of the stabilization time preceding (63) (not read; unverified), for the sampling rule, separation and time conventions. The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (not read; unverified).
