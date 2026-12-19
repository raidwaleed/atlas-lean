# Posterior regret and information identities for Thompson sampling

In the finite Bayesian decision model, fix an integer round $t\ge 1$ under Thompson sampling. Write $\alpha_a=\mathbb P_t(A^*=a)$ and $S=\{a\in\mathcal A:\alpha_a>0\}$. For $a,b\in S$, put $Q_a=\mathcal L_t(Y_{t,a})$ and $Q_{a\mid b}=\mathcal L_t(Y_{t,a}\mid A^*=b)$, where $\mathcal L_t$ denotes law under the posterior given the history. Define $\Delta_{ab}=\int R\,dQ_{a\mid b}-\int R\,dQ_a$. Write $D(P\|Q)=\int\log(dP/dQ)\,dP$ for KL divergence when $P$ is absolutely continuous with respect to $Q$. The mixture formula $Q_a=\sum_{b\in S}\alpha_b Q_{a\mid b}$ ensures that every divergence below is defined and finite: $Q_a$ dominates $\alpha_b Q_{a\mid b}$.

Almost surely, the posterior expected reward gap $\delta_t$ and information gain $g_t$ are

$$
\delta_t=\sum_{a\in S}\alpha_a\Delta_{aa},\qquad
 g_t=\sum_{a\in S}\alpha_a I_t(A^*;Y_{t,a})=\sum_{a,b\in S}\alpha_a\alpha_b D(Q_{a\mid b}\|Q_a).
$$

The restriction to $S$ avoids conditioning on zero-probability events.

## Proof

Under the posterior law, the chosen action is independent of $(A^*,Y_t)$, so it reveals no information about $A^*$. Given $A_t=a$, the selected outcome is $Y_{t,a}$ and its joint law with $A^*$ is unchanged. The mutual-information chain rule therefore gives the average of $I_t(A^*;Y_{t,a})$ with weights $\mathbb P_t(A_t=a)=\alpha_a$. The KL form of mutual information gives the double sum. For regret, condition the benchmark reward on $A^*=a$ and the played reward on $A_t=a$. Both averages use the same weights by probability matching; independence replaces the played reward's conditional mean with its unconditional posterior mean at $a$.

No step needs discrete outcomes, because the information gain can also be computed directly. By independence and probability matching, the joint posterior law of $A^*$ and $(A_t,Y_{t,A_t})$ gives the event $A^*=b$, $A_t=a$, $Y_{t,a}\in B$ the mass $\alpha_a\alpha_bQ_{a\mid b}(B)$, for $a,b\in S$ and every Borel set $B$. The product of the laws of $A^*$ and $(A_t,Y_{t,A_t})$ gives the corresponding set the mass $\alpha_a\alpha_bQ_a(B)$. On this part of the space the first law therefore has density $dQ_{a\mid b}/dQ_a$ with respect to the second, and integrating the logarithm of the density against the first law gives the double sum for $g_t$. The same computation for $A^*$ and $Y_{t,a}$ alone gives $I_t(A^*;Y_{t,a})=\sum_{b\in S}\alpha_bD(Q_{a\mid b}\|Q_a)$.

## Depends on

- [Posterior information ratio](posterior-information-ratio.md)
- [Regular conditional distribution (measure-valued family)](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Mutual information of a joint probability measure](../../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md): in nats here.
- [Relative entropy of measures](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Posterior information ratio](posterior-information-ratio.md) (posterior independence and probability matching)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measure Mutual Information prod eq zero](../../../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/reference-output-kl-identity/measure-mutual-information-prod-eq-zero.md): the chosen action alone carries no information.
- [Conditional Mutual Information](../../../../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/conditional-mutual-information.md): the definition for the chain rule, not the posterior KL decomposition.

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §6.1, Proposition 2, pp. 14–15; §3, Facts 4–6 and 8, pp. 9–10; §4, p. 11; Appendix C, pp. 24–25. [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
