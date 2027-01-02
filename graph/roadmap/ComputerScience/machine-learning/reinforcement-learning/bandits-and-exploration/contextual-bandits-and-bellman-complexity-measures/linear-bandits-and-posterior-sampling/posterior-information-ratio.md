# Posterior information ratio

Let $\mathcal A$ be a finite nonempty action set and let $\mathcal Y$ be a nonempty subset of a finite-dimensional Euclidean space, with the Borel $\sigma$-algebra restricted to it; it need not be a Borel set itself. On a probability space with probability law $\mathbb P$, draw a random outcome law $p^*$ on $\mathcal Y^{\mathcal A}$ from a prior. Conditional on $p^*$, the vectors $Y_t=(Y_{t,a})_{a\in\mathcal A}$ for integers $t\ge 1$ are independent with common law $p^*$. Let $R:\mathcal Y\to\mathbb R$ be a bounded measurable reward function with $\sup R-\inf R\le 1$. Let $A^*$ be any optimal action: a random action that is determined by $p^*$ and maximizes $\mathbb E[R(Y_{t,a})\mid p^*]$ over $a\in\mathcal A$. Ties may be broken by a fixed order or by any other rule that depends on $p^*$ alone. The conditional laws are stationary, so this benchmark does not depend on $t$. This is the setting of [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md).

In round $t$, the policy chooses $A_t\in\mathcal A$ and observes $Y_{t,A_t}$. Put $Z_t=(A_t,Y_{t,A_t})$ and $\mathcal F_t=\sigma(Z_1,\ldots,Z_{t-1})$, with $\mathcal F_1$ trivial. The action is a measurable function of history and fresh randomization independent of the model, all outcomes, and all other rounds' randomization. Thus, under the posterior given $\mathcal F_t$, $A_t$ is jointly independent of $(A^*,Y_t)$. Write $\mathbb P_t$ and $\mathbb E_t$ for posterior probability and expectation. Thompson sampling uses this randomization to match the posterior probabilities: $\mathbb P_t(A_t=a)=\mathbb P_t(A^*=a)$ for each $a\in\mathcal A$.

Posterior laws of outcomes are regular conditional distributions on the whole Euclidean space, which exist whether or not $\mathcal Y$ is a Borel set. A measurable function on $\mathcal Y$ with real or Euclidean values has a Borel extension to the whole space, coordinate by coordinate, and the extension of $R$ can keep the bounds of $R$. Where posterior laws are used, such a function stands for one fixed extension. Any two extensions agree at every outcome in $\mathcal Y$, so for almost every history they agree almost surely under the posterior law of the outcome.

For a probability vector $q=(q_a)_{a\in\mathcal A}$, set $h(q)=-\sum_{a\in\mathcal A}q_a\log q_a$, using natural logarithms and $0\log 0=0$. Write $q_t=(\mathbb P(A^*=a\mid\mathcal F_t))_{a\in\mathcal A}$ and $q_{t+1}=(\mathbb P(A^*=a\mid\mathcal F_{t+1}))_{a\in\mathcal A}$. The posterior expected reward gap $\delta_t$ and posterior information gain $g_t$ are

$$
\delta_t=\mathbb E_t[R(Y_{t,A^*})-R(Y_{t,A_t})],\qquad g_t=I_t(A^*;Z_t)=h(q_t)-\mathbb E_t[h(q_{t+1})].
$$

Here $I_t(X;Y)$ is the relative entropy, in nats, of the joint posterior law of two random variables $X$ and $Y$ from the product of its marginals. Thus $I_t$ is mutual information evaluated under the posterior law at the realized history, not yet averaged over histories. The two forms of $g_t$ agree because $A^*$ takes finitely many values: on the event $A^*=a$, the joint law of $A^*$ and $Z_t$ has density $\mathbb P_t(A^*=a\mid Z_t)/\mathbb P_t(A^*=a)$ with respect to the product of the marginals, and the posterior mean of its logarithm is $h(q_t)-\mathbb E_t[h(q_{t+1})]$. Both $\delta_t$ and $g_t$ are nonnegative almost surely: conditional on the model, the benchmark maximizes mean reward, and the entropy reduction is nonnegative by concavity of entropy.

**Definition.** The posterior information ratio in round $t$ is $\Gamma_t=\delta_t^2/g_t$ when $g_t>0$. It is $0$ when $\delta_t=g_t=0$ and $+\infty$ when $\delta_t>0$ and $g_t=0$. For a finite constant $c\ge 0$, the bound $\Gamma_t\le c$ therefore says exactly that $\delta_t^2\le c\,g_t$. This form involves no division, and at zero gain it requires $\delta_t=0$.

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Regular conditional distribution (measure-valued family)](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Mutual information of a joint probability measure](../../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md): the value in bits is multiplied by $\ln 2$ here.
- [Relative entropy of measures](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Existence of measure-valued regular conditional distributions given a sub-σ-algebra](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution-2.md): for the posterior laws of outcomes.
- [Factoring a map measurable for a pullback sigma-algebra](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/doob-dynkin-measurable-factorization/factoring-a-map-measurable-for-a-pullback-sigma.md): for the Borel extensions, with the inclusion of $\mathcal Y$ in the Euclidean space as the map.

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §2, pp. 6–7 (model and randomized policies); §3, (5)–(6), pp. 8–9; §3.1, p. 10 (posterior notation); §4, p. 11 (probability matching); §5, p. 12 (information ratio); §§6.3–6.5, pp. 16–18 (bounds on its numerator). [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
