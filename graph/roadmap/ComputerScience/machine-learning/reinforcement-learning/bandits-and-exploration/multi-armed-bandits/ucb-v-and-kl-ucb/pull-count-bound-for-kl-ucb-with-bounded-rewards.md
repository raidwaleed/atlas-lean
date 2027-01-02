# Pull-count bound for kl-UCB with bounded rewards

Consider a stochastic bandit with $K\ge 2$ arms. Each arm $b$ has a reward distribution supported on $[0,1]$ with mean $\mu_b$, and $\mu^\star=\max_b\mu_b$. Run kl-UCB with the binary relative entropy $d_{\mathrm{BER}}$, pulling each arm once before selecting an arm of maximal index in each subsequent round. Use $f(t)=\log t+3\log\log t$ for integers $t\ge 3$ and $f(1)=f(2)=f(3)$, where $\log$ is the natural logarithm. Let $N_a(T)$ count the pulls of arm $a$ in rounds $1,\ldots,T$.

Suppose $\mu^\star<1$. For every suboptimal arm $a$ with $0<\mu_a<\mu^\star$, put

$$
D=d_{\mathrm{BER}}(\mu_a,\mu^\star),\qquad L=\log\frac{\mu^\star(1-\mu_a)}{\mu_a(1-\mu^\star)}.
$$

Both $D$ and $L$ are positive. For every integer horizon $T\ge\max\{K,3\}$,

$$
\mathbb E[N_a(T)]\le \frac{\log T}{D}+\frac{\sqrt{2\pi}\,L}{D^{3/2}}\sqrt{\log T+3\log\log T}+\left(4e+\frac{3}{D}\right)\log\log T+\frac{2L^2}{D^2}+6,
$$

where $e$ is the base of the natural logarithm. The expectation is over the rewards and any randomness in tie-breaking. The reward distributions need not be Bernoulli.

## Depends on

- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Binary relative entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Pull-count decomposition for bounded-reward kl-UCB](kl-ucb-pull-count-decomposition.md)
- [Sum of optimal-arm index underestimation probabilities](kl-ucb-optimal-index-underestimation-sum.md)
- [Fixed-sample remainder for a suboptimal kl-UCB arm](kl-ucb-suboptimal-arm-remainder.md)
- [Strict lower deviation under predictable sampling](strict-lower-deviation-for-predictable-sampling.md)

## Remarks

Use the decomposition with cutoff $\lceil f(T)/D\rceil$. Initialization and the ceiling contribute at most $f(T)/D+2$ together. The two remainder bounds then give the displayed inequality after expanding $f(T)/D$. The interior-mean hypotheses keep the displayed log ratio finite, and $T\ge K$ ensures initialization has finished. For $3\le T<K$ one stops after the first $T$ distinct initial pulls, and the same inequality follows directly from $N_a(T)\le 1$ and a right side $\ge 6$.

Corollary 1 names every suboptimal arm, but gives no convention for the log ratio $L$ when $\mu_a=0$ or $\mu^\star=1$; no finite value is assigned to it here. If all arms tie (their means are all equal), there is no suboptimal arm, and the bound applies to none of them.

The two remainder bounds can also be proved along the authors' own route for exponential families (arXiv:1210.1136v3, Appendix A), with Bernoulli laws of the given means in place of the reward laws.

*Optimal arm* (Appendix A.1, pp. 1–3, Lemma 2). Let $a^\star$ be an optimal arm, $U_{a^\star}(t)$ its index after a round $t$ with $K\le t\le T-1$, when every arm has been pulled, and $N$ and $\widehat\mu$ its pull count and empirical mean then. The [strict deviation bound](strict-lower-deviation-for-predictable-sampling.md) holds at every level $0<\delta<f(t)$. Let $\delta$ increase to $f(t)$. By [continuity from above](../../../../../../Probability/correlation-inequalities/harris-fkg-bk/harris-inequality/ih-tendsto-measure-real-i-inter.md),

$$
\mathbb P\{U_{a^\star}(t)\le\mu^\star\}\le\mathbb P\{\widehat\mu<\mu^\star,\ N d_{\mathrm{BER}}(\widehat\mu,\mu^\star)\ge f(t)\}\le e\,\lceil f(t)\log t\rceil\,e^{-f(t)}.
$$

Sum this over $\max\{K,3\}\le t\le T-1$, and for $K=2$ bound the term at $t=2$ by one. This gives the bound $4e\log\log T+4$.

*Suboptimal arm* (Appendix A.2, pp. 3–7, with Lemma 3). Put $p=\mu_a$, $q=\mu^\star$, $F=f(T)$ and $m=\lceil F/D\rceil$. Let $\overline X_n$ be the mean of the first $n$ entries of arm $a$'s reward stack: they are [independent](../i-indep-fun-stack-fin.md) draws from its law, and the [reward-stack model](../reward-stack-model-of-a-stochastic-bandit.md) gives the history [the same law](../equality-in-law-of-the-reward-stack-and-canonical-bandit-models.md) as the canonical model. For real $x\ge m$ let $r_x\in[p,q)$ be the solution of $d_{\mathrm{BER}}(r_x,q)=F/x$. After $n>m$ draws a mean above $q$ is feasible only if $\overline X_n\ge r_n$, since $d_{\mathrm{BER}}(\cdot,q)$ decreases on $[0,q]$. Moreover

$$
\sum_{n>m}\mathbb P\{\overline X_n\ge r_n\}\le\sum_{n>m}e^{-n d_{\mathrm{BER}}(r_n,p)}\le\int_m^\infty e^{-x d_{\mathrm{BER}}(r_x,p)}\,dx\le\frac{\sqrt{2\pi F}\,L}{D^{3/2}}+\frac{2L^2}{D^2}.
$$

The first inequality is the [Chernoff bound](../../../../../../Probability/large-deviations/cram-r-s-theorem/cramer-upper-bound.md) with the [moment generating function of the Bernoulli law](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/moment-generating-function-below-the-bernoulli-one.md). The second [compares a sum with an integral](../../../../../../Analysis/sequences-and-series/convergence/convergence-tests/sum-integral-comparisons/sum-mul-le-integral-le-sum-mul-of-antito.md): $r_x$ increases with $x$, so the integrand decreases. For the third, [convexity](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/convexity-of-the-binary-relative-entropy.md) gives $r_x-p\ge(D-F/x)/L$, and the variance bound $1/4$ of Bernoulli laws, that is the [binary Pinsker inequality](../../../../../../InformationTheory/information-inequalities/binary-pinsker-of-mem-icc.md), gives $d_{\mathrm{BER}}(r_x,p)\ge2(r_x-p)^2$. Split the integral at $x=2F/D$. A [Gaussian integral](../../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md) in the variable $D-F/x$ bounds the lower part, an exponential integral the upper part.

With the counting term $f(T)/D+2$ the two estimates give the bound again (Appendix A.3, p. 8). Both displays are steps for bounded rewards, not statements of Corollary 1.

## Informally uses

- [Two-sum bound for generic KL-UCB](two-sum-bound-for-kl-ucb.md)

## Related topics

- [Regret of a bandit policy](../canonical-bandit-model/regret.md)
- [Regret decomposition for stochastic bandits](../regret-decomposition-for-stochastic-bandits.md)

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, “Kullback–Leibler upper confidence bounds for optimal sequential allocation,” *The Annals of Statistics* 41(3) (2013), 1516–1541, <https://arxiv.org/pdf/1210.1136v4>: reprint Section 2.1, pp. 5–6, for arm means and pull counts; Section 4.1, Algorithm 2, p. 13, for initialization and index selection; Section 6.1, Corollary 1, p. 17, for the bound.
- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, earlier manuscript of the same paper, [arXiv:1210.1136v3](https://arxiv.org/pdf/1210.1136v3), Appendix A, §§A.1–A.3, separately numbered pp. 1–8. It is cited only for the second route in the remarks; the bound is from the published paper.
- A. Garivier and O. Cappé, [*The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf), COLT 2011, PMLR 19, 359–376: §2, pp. 362–363, for the conventions of the divergence; §6, pp. 371–372, Lemma 8, for the threshold and the exponential estimate at a fixed pull count, with a different cutoff; Appendix A, Lemma 9 and Theorem 10, pp. 374–376, for the Bernoulli comparison and the strict lower deviation. Its Algorithm 1 evaluates $f$ at the round about to be played; here $f$ is evaluated at the last completed round, as in the 2013 paper.
