# Stopped likelihood ratios and Wald's identity for adaptive experiments

Fix a possibly randomized policy in the [adaptive experiment model](adaptive-experiments-and-sequential-tests.md) and two distinct hypotheses $i,j$. Write $Z_{ij}(n)=\log(L_i(n)/L_j(n))$ for the log ratio of their history likelihoods. Under $i$, almost surely,

$$
Z_{ij}(n)=\sum_{t=1}^n X_t,\qquad X_t=\ell_{ij}^{U_t}(Y_t),\qquad
\mathbb E_i[X_t\mid\mathcal F_{t-1},U_t]=D_{ij}(U_t).
$$

Here $U_t$ is the experiment, $Y_t$ its observation, $\ell_{ij}^e$ the single-observation log density ratio and $D_{ij}(e)$ its mean under $i$. Given $U_t$, the increment $X_t$ is independent of the preceding history under $i$.

Let $N$ be a stopping time finite almost surely under both hypotheses. For every event $A$ observable at $N$ (that is, $A\cap\{N=n\}\in\mathcal F_n$ for each finite $n$),

$$
\mathbb P_j(A)=\mathbb E_i[\mathbf 1_A\exp(-Z_{ij}(N))].
$$

If $\mathbb E_i N<\infty$, then $Z_{ij}(N)$ is integrable under $i$ and, writing $T_e(N)=\sum_{t=1}^N\mathbf 1_{\{U_t=e\}}$,

$$
\mathbb E_i Z_{ij}(N)=\sum_{e\in\mathcal E}\mathbb E_i[T_e(N)]D_{ij}(e).
$$

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Filtration of the first $n$ observations](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)
- [Observable stopping decisions](../../../stochastic-processes/stopping-times/observable-stopping-decisions.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Pull count at a stopping time](../../../../ComputerScience/machine-learning/reinforcement-learning/bandits-and-exploration/best-arm-identification/stopped-pull-count.md): count the selected experiment through the last draw, indexing rounds from one here.
- [Conditional independence given a discrete variable](../../../nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Likelihood of a finite adaptive history](likelihood-of-a-finite-adaptive-history.md): apply to $A_n=A\cap\{N=n\}$ for each $n\ge0$.
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): the slices are disjoint and exhaust $A$ up to a null set under $j$.
- [Integrating a countable sum of nonnegative functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md): under $i$ sum the nonnegative terms $\mathbf1_{A_n}e^{-Z_{ij}(n)}$.
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the finite-time log-ratio identities hold simultaneously outside one null set.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): the second-moment assumption on each $\ell_{ij}^e$ implies integrability for the probability law $P_i^e$.
- [An observation score given the current experiment](an-observation-score-given-the-current-experiment.md): take $g_e=\ell_{ij}^e$ to obtain the conditional independence and the mean $D_{ij}(U_t)$.
- [Summing adaptive scores through the last draw](summing-adaptive-scores-through-the-last-draw.md): use the same scores and the simultaneous log-ratio identities at $n=N$.

## Expansion

For the change of law, the sum on the expectation side is $\mathbf1_A e^{-Z_{ij}(N)}$ almost surely because $N$ is finite under $i$. On the probability side finiteness under $j$ rules out missing mass at infinity. This argument needs no bound on the expected duration. In contrast, the signed sum in the last assertion uses $\mathbb E_iN<\infty$ to control both parts. If $N=0$, the likelihood ratio is one and every count is zero.

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §§II–III, pp. 2–3, (1)–(3), and Appendix B.1, p. 11, definition of $Z_{ij}$ (model and notation). The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22).
- E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models* (2016), §1, pp. 1–2, §2, p. 7, and Appendix A–A.1, pp. 24–25, Lemma 18 and (18), for the count and stopped-likelihood conventions with predictable arm choices and real observations. The [arXiv:1407.4443v2 listing](https://arxiv.org/abs/1407.4443v2) records publication in *Journal of Machine Learning Research* (listing read 2026-12-22). The result for randomized policies on the stated observation space is derived here.
