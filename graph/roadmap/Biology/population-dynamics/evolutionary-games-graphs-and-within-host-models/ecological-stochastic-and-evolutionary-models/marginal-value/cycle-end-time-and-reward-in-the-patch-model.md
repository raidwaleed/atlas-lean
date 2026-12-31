# Cycle-end time and reward in the patch model

A forager visits patches of types $1,\ldots,k$, where $k\ge1$. Cycle $n\ge1$ consists of travel for a nonnegative real time $T_n$ followed by a visit to a patch of type $I_n$. The pairs $(T_n,I_n)$ are independent and identically distributed, with

$$
\mathbb P(I_1=i)=p_i,\qquad 0 < \mathbb E[T_1]=\tau < \infty.
$$

Travel time and patch type may be dependent within a pair. Fix a finite residence time $t_i\ge0$ and a finite total gain $g_i(t_i)$ for each type. The cycle length and reward are $L_n=T_n+t_{I_n}$ and $R_n=g_{I_n}(t_{I_n})$. Write

$$
D_n=\sum_{j=1}^n L_j,\qquad C_n=\sum_{j=1}^n R_j,\qquad D_0=C_0=0.
$$

Thus $D_n$ is the completion time of the $n$th patch and $C_n$ is the accumulated reward through that patch. Some cycles may have length zero. On a single event of probability one,

$$
\frac{D_n}{n}\longrightarrow \ell=\tau+\sum_{i=1}^k p_i t_i>0,
\qquad
\frac{C_n}{n}\longrightarrow r=\sum_{i=1}^k p_i g_i(t_i).
$$

## Depends on

- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)

## Proof depends on

- [Measurable functions of independent random variables are independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Measurable maps preserve equality in distribution](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/measurable-maps-preserve-equality-in-distribution.md)
- [Expectation of a function of a finite-valued random variable](../../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/integral-comp-eq-sum-of-measure-real-pre.md)
- [Strong law of large numbers](../../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md), for the two cycle averages.

## Sources

The two limits are derived here. For the general cycle model, see ATLAS, [Renewal-reward theorem](../../../../../Probability/point-processes/renewal-processes/renewal-reward-theorem.md), and the external reference there (not read; unverified).
