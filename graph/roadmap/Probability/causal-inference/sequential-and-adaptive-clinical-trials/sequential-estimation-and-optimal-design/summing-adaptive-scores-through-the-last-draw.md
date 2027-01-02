# Summing adaptive scores through the last draw

In the adaptive experiment model under $i$, let $g_e$ be integrable real observation scores for $P_i^e$, and put $m_e=\int g_e\,dP_i^e$. Let $N$ be a stopping time for the histories with $\mathbb E_iN<\infty$. Write $T_e(N)=\sum_{t=1}^N\mathbf1_{\{U_t=e\}}$. Then $\sum_{t=1}^N g_{U_t}(Y_t)$ is integrable and

$$\mathbb E_i\left[\sum_{t=1}^N g_{U_t}(Y_t)\right]=\sum_{e\in\mathcal E}m_e\,\mathbb E_i T_e(N).$$

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Observable stopping decisions](../../../stochastic-processes/stopping-times/observable-stopping-decisions.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Pull count at a stopping time](../../../../ComputerScience/machine-learning/reinforcement-learning/bandits-and-exploration/best-arm-identification/stopped-pull-count.md): count the selected experiment through the last draw, indexing rounds from one here.
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [An observation score given the current experiment](an-observation-score-given-the-current-experiment.md): apply to $|g_e|$ and to both nonnegative parts of $g_e$.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): $\{N\ge t\}=\{N\le t-1\}^{c}$ belongs to $\mathcal F_{t-1}$, so it can be used as a test event even before conditioning on $U_t$.
- [Integrating a countable sum of nonnegative functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md): sum the nonnegative contributions in time and sum the counts of each experiment.
- [Tail-sum formula for a random time](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md): $\sum_{t\ge1}\mathbb P_i(N\ge t)=\mathbb E_iN$ with the index shifted by one.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): each term for a fixed experiment has mass $\mathbb P_i(N\ge t,U_t=e)$ times its mean.
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): subtract the expectations of the two finite nonnegative sums only after proving absolute integrability.

## Expansion

For nonnegative scores, the contribution at $t$ is $\sum_e m_e\mathbb P_i(N\ge t,U_t=e)$. For the absolute scores this is at most $M\mathbb P_i(N\ge t)$ with $M=\max_e\int|g_e|\,dP_i^e<\infty$. Thus the expected sum of absolute scores is at most $M\mathbb E_iN$. For each sign separately, summing the joint probabilities over $t$ gives $\mathbb E_i T_e(N)$. The event $N\ge t$ includes the last draw; replacing it by $N>t$ would in general test the current observation.

## Sources

- The result is derived here.
