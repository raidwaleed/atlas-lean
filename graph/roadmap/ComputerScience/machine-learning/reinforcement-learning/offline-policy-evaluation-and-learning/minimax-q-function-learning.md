# Minimax Q-function learning

Use the setting of the [discounted state-action density ratio](discounted-state-action-density-ratio.md): finite $\mathcal X=S\times A$, discount $\gamma\in[0,1)$, initial distribution $d_0$, target policy $\pi_e$, and $n\ge1$ data tuples $(s,a,r,s')$, where $d_{\pi_b}$ is the law of $(s,a)$. Write $\mathbb E_{d_{\pi_b}}$ for the expectation over one tuple and $\mathbb E_n$ for the empirical average over the $n$ tuples. For $q:\mathcal X\to\mathbb R$ write $q(s,\pi_e)=\mathbb E_{a\sim\pi_e(\cdot\mid s)}[q(s,a)]$.

**Loss and value estimate.** The [loss](minimax-q-function-learning-loss.md) and the [value estimate](minimax-q-function-learning-value-estimate.md) of minimax Q-function learning, taken with the policy $\pi_e$, the data weights $d_{\pi_b}$, the initial weights $d_0$ and the mean rewards, are here

$$
L_{\mathrm q}(q,g)=\mathbb E_{d_{\pi_b}}\Big[g(s,a)\big(r+\gamma\,q(s',\pi_e)-q(s,a)\big)\Big],
\qquad
R_{\mathrm q}[q]=(1-\gamma)\,\mathbb E_{s\sim d_0}\big[q(s,\pi_e)\big]
$$

for $q,g:\mathcal X\to\mathbb R$. The [sample loss](minimax-q-function-learning-sample-loss.md) $L_{\mathrm q,n}$ is $L_{\mathrm q}$ with $\mathbb E_n$ in place of $\mathbb E_{d_{\pi_b}}$. $R_{\mathrm q}[q]$ is the normalized return that $q$ would give if it were the action value $Q^{\pi_e}$; it is computed from $d_0$ and $\pi_e$, without the data.

**Estimator.** Given nonempty classes $\mathcal Q$ and $\mathcal G$ of functions $\mathcal X\to\mathbb R$, the [worst squared violations](worst-squared-violation.md)

$$
\Psi(q)=\sup_{g\in\mathcal G}L_{\mathrm q}(q,g)^{2},
\qquad
\Psi_n(q)=\sup_{g\in\mathcal G}L_{\mathrm q,n}(q,g)^{2}
$$

are extended nonnegative reals, possibly $+\infty$. The population estimator $\hat q$ of $Q^{\pi_e}$ is any minimizer of $\Psi$ over $\mathcal Q$, and the sample estimator $\hat q_n$ any minimizer of $\Psi_n$ over $\mathcal Q$ for the given data; the off-policy estimate is $R_{\mathrm q}[\hat q_n]$. The sample estimator does not use $\pi_b$.

The source writes these as $\operatorname{arg\,min}_{q}\max_{g}$ without discussing existence. The page uses the supremum because the maximum over $\mathcal G$ need not be attained, and $\hat q$ (or $\hat q_n$) is defined when the infimum of $\Psi$ (of $\Psi_n$) over $\mathcal Q$ is attained and finite. This holds, for example, when $\mathcal Q$ and $\mathcal G$ are finite and nonempty, and in the linear case below when its matrix is nonsingular (for $\hat q$, the population matrix obtained by replacing $\mathbb E_n$ with $\mathbb E_{d_{\pi_b}}$).

When $g$ is the density ratio from $d_{\pi_b}$ to a distribution $\nu$ that charges only pairs charged by $d_{\pi_b}$, $L_{\mathrm q}(q,g)$ is the average Bellman error $\mathbb E_\nu[r+\gamma q(s',\pi_e)-q(s,a)]$. The action value $Q^{\pi_e}$ satisfies $L_{\mathrm q}(Q^{\pi_e},g)=0$ for every $g$, and if $d_{\pi_b}(s,a)>0$ for all $(s,a)$ it is the only function that does (Uehara, Huang and Jiang, Lemma 4).

With $\mathcal G=\{g:\mathbb E_{d_{\pi_b}}[g^2]\le 1\}$, $\Psi(q)$ is the squared Bellman error $\mathbb E_{d_{\pi_b}}[((B^{\pi_e}q)(s,a)-q(s,a))^2]$ (their Example 5), where $B^{\pi_e}$ is the [policy Bellman operator](../stochastic-approximation-and-q-learning/temporal-difference-learning/return-based-off-policy-learning/q-function-bellman-operator.md)

$$
(B^{\pi_e}q)(s,a)=\mathbb E_{r\sim\mathcal R(s,a),\,s'\sim P(\cdot\mid s,a)}\big[r+\gamma\,q(s',\pi_e)\big],
$$

whose unique fixed point is $Q^{\pi_e}$; here the supremum is attained, by the Cauchy–Schwarz inequality in $L^2(d_{\pi_b})$.

When $\mathcal Q$ and $\mathcal G$ are both the class of all linear functions $\phi^{\top}\alpha$ of a common feature map $\phi:\mathcal X\to\mathbb R^k$, with $\phi(s,\pi_e)$ taken componentwise (their Example 7), $\Psi_n(\phi^{\top}\alpha)$ is $0$ when $\mathbb E_n[\phi(s,a)\phi(s,a)^{\top}-\gamma\phi(s,a)\phi(s',\pi_e)^{\top}]\,\alpha=\mathbb E_n[r\,\phi(s,a)]$ and $+\infty$ otherwise, so when that matrix is nonsingular the closed-form $\alpha$ gives the unique minimizer, which is LSTDQ.

## Depends on

- [Discounted state-action density ratio](discounted-state-action-density-ratio.md)
- [Action value of a stochastic policy](../performance-difference-lemma/stoch-qvalue.md)
- [Loss of minimax Q-function learning](minimax-q-function-learning-loss.md)
- [Value estimate of minimax Q-function learning](minimax-q-function-learning-value-estimate.md)
- [Sample loss of minimax Q-function learning](minimax-q-function-learning-sample-loss.md)
- [Worst squared violation over a class of discriminators](worst-squared-violation.md)

## Proof depends on

None. This page is a definition.

## Expansion

The loss swaps the roles of the two function classes in [minimax weight learning](minimax-weight-learning.md): there the unknown $Q^{\pi_e}$ is replaced by discriminators, here the unknown $w_{\pi_e/\pi_b}$ is. Under the coverage condition $d_{\pi_e,\gamma}(s,a)\le C_w\,d_{\pi_b}(s,a)$ of the [discounted state-action density ratio](discounted-state-action-density-ratio.md), taking $g=w_{\pi_e/\pi_b}$ turns $L_{\mathrm q}(q,g)$ into the average Bellman error under $d_{\pi_e,\gamma}$, which equals $R_{\pi_e}-R_{\mathrm q}[q]$ by a telescoping argument over the discounted occupancy.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §5, Eq. (12), the MQL loss and estimator, Lemma 4, Examples 5 and 7; proofs in Appendix B.
