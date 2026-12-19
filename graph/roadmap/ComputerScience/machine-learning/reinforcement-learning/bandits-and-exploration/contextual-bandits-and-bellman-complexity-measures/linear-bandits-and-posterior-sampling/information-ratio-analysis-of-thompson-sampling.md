# Information-theoretic analysis of Thompson sampling

**Theorem (Russo and Van Roy, Proposition 1).** In the finite Bayesian decision model of the [posterior information ratio](posterior-information-ratio.md), let $A^*$ be any optimal action determined by the outcome law $p^*$, and let $A_t$ be chosen by Thompson sampling, which matches the posterior probabilities of this $A^*$. Let $T\ge 1$ be an integer and let $\Gamma$ be a finite nonnegative real number. If the posterior information ratio satisfies $\Gamma_t\le\Gamma$ almost surely for every $t\in\{1,\ldots,T\}$, then the [Bayesian regret](bayesian-regret-with-partial-feedback.md) $B_T(\pi^{\mathrm{TS}})$ of Thompson sampling satisfies

$$
B_T(\pi^{\mathrm{TS}})=\mathbb E\!\left[\sum_{t=1}^T\bigl(R(Y_{t,A^*})-R(Y_{t,A_t})\bigr)\right]\le\sqrt{\Gamma T H(A^*)}.
$$

Here $Y_{t,a}$ is the outcome associated with action $a$ in round $t$, $R$ is the reward function, and the expectation averages over the prior, the outcomes, and the policy randomization. The prior Shannon entropy is $H(A^*)=-\sum_{a\in\mathcal A}\mathbb P(A^*=a)\log\mathbb P(A^*=a)$, where $0\log 0=0$ and logarithms are natural. In particular, $H(A^*)\le\log|\mathcal A|$. When several actions are optimal, $H(A^*)$ can depend on which of them $A^*$ picks; the bound holds for every such choice.

## Proof

Write $\delta_t$ for the posterior expected reward gap and $g_t$ for the posterior information gain. The ratio bound and its zero-denominator conventions give $\delta_t^2\le\Gamma g_t$, including when $g_t=0$. The tower property writes Bayesian regret as $\sum_{t=1}^T\mathbb E\delta_t$. Cauchy–Schwarz across rounds and then over histories gives

$$
\sum_{t=1}^T\mathbb E\delta_t\le\mathbb E\!\left[\sqrt{\Gamma T\sum_{t=1}^T g_t}\right]\le\sqrt{\Gamma T\sum_{t=1}^T\mathbb E g_t}\le\sqrt{\Gamma T H(A^*)}.
$$

The last inequality is the entropy budget. This argument does not use probability matching: the same implication holds for any policy in the model that satisfies the ratio bound.

## Consequences for feedback models

- **Finite bandit feedback.** For $K=|\mathcal A|$ actions, $\Gamma_t\le K/2$, giving Bayesian regret at most $\sqrt{KT H(A^*)/2}\le\sqrt{KT\log K/2}$. This is also the standard-basis specialization of the linear bound.
- **Linear bandit feedback.** If $\mathcal A\subset\mathbb R^d$ and the mean rewards under each outcome law are linear in the action, $\Gamma_t\le d/2$, giving Bayesian regret at most $\sqrt{dT H(A^*)/2}\le\sqrt{dT\log K/2}$.
- **Full information.** Suppose that in every round $t$ there is a random variable $W_t$ with values in a measurable space $\mathcal W$ such that $Y_{t,a}=(a,W_t)$ for every action $a$, so that the same observation $W_t$ is revealed whichever action is played. For each $a$, let the map $w\mapsto(a,w)$ from $\mathcal W$ to $\mathcal Y$ be measurable, and let a measurable map $s_a:\mathcal Y\to\mathcal W$ recover the observation: $s_a(Y_{t,a})=W_t$ for every $t$. Then $\Gamma_t\le 1/2$ almost surely for every $t\ge 1$, giving Bayesian regret at most $\sqrt{T H(A^*)/2}\le\sqrt{T\log K/2}$.

For the full-information bound, fix a history and write $\alpha_a=\mathbb P(A^*=a\mid\mathcal F_t)$, where $\mathcal F_t$ is the history before round $t$. For each $a$ with $\alpha_a>0$ and any action $b$, let $D_a$ be the KL divergence from the posterior law of $Y_{t,b}=(b,W_t)$ given $A^*=a$ to its unconditioned posterior law. The choice of $b$ makes no difference. For another action $c$, the maps $y\mapsto(c,s_b(y))$ and $y\mapsto(b,s_c(y))$ are measurable on $\mathcal Y$ and have values in the Euclidean space, so each has a Borel extension to the whole space. The first turns $Y_{t,b}$ into $Y_{t,c}$, and the second turns it back. For almost every history they therefore carry the posterior laws of the two outcomes into each other, both unconditioned and given $A^*=a$, and the data-processing inequality bounds each divergence by the other. Only these two maps are extended, not $s_b$ and $s_c$ themselves, whose values lie in $\mathcal W$. The posterior information identity therefore gives $g_t=\sum_{a:\alpha_a>0}\alpha_a D_a$. Applying the bounded-reward mean inequality (Fact 9) to the reward $R(a,W_t)$ in each summand of the posterior regret identity gives

$$
0\le\delta_t\le\sum_{a:\alpha_a>0}\alpha_a\sqrt{D_a/2}\le\sqrt{g_t/2}.
$$

The last step is Jensen's inequality for the square root. This also handles zero information gain, since then $\delta_t=0$.

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Posterior information ratio](posterior-information-ratio.md)
- [Shannon entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Entropy in nats and entropy in bits](../../../../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)
- [Measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) (full-information consequence)

## Proof depends on

- [The entropy budget for learning the optimal action](optimal-action-entropy-budget.md)
- [Posterior regret and information identities for Thompson sampling](probability-matching-posterior-identities.md) (full-information consequence)
- [The information ratio bound for linear bandits](linear-bandit-information-ratio-bound.md) (finite and linear bandit consequences)
- [Tower property of conditional expectation](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Entropy is at most the logarithm of the alphabet size](../../../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md): in bits there.
- [Pinsker's inequality for probability measures](../../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md) (full-information consequence)
- [Expectations of bounded test functions differ by at most twice the total variation](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/integral-sub-integral-le-two-mul-total-v.md): applied to a centered and rescaled reward in the bounded-reward mean inequality (full-information consequence).
- [Data-processing inequality for the Kullback–Leibler divergence](../../../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md): applied in both directions as in step (d) of Proposition 4, here to Borel extensions of $y\mapsto(c,s_b(y))$ and $y\mapsto(b,s_c(y))$ (full-information consequence).
- [Finite Jensen inequality for concave functions](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md) (full-information consequence)

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §5, Proposition 1, pp. 12–13; §6.2, Fact 9, p. 15 and Appendix A.1, pp. 20–21; §§6.3–6.5, Propositions 3–5, pp. 16–19 (full information: §6.4, Proposition 4 and its proof, p. 17). [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
