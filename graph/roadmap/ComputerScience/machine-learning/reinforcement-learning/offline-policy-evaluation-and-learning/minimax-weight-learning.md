# Minimax weight learning

Use the setting of the [discounted state-action density ratio](discounted-state-action-density-ratio.md): finite $\mathcal X=S\times A$, discount $\gamma\in[0,1)$, initial distribution $d_0$, target policy $\pi_e$, and $n\ge1$ data tuples $(s,a,r,s')$, where $d_{\pi_b}$ is the law of $(s,a)$. Write $\mathbb E_{d_{\pi_b}}$ for the expectation over one tuple and $\mathbb E_n$ for the empirical average over the $n$ tuples. For $f:\mathcal X\to\mathbb R$ write $f(s,\pi_e)=\mathbb E_{a\sim\pi_e(\cdot\mid s)}[f(s,a)]$.

**Loss and value estimate.** The [loss](minimax-weight-learning-loss.md) and the [value estimate](minimax-weight-learning-value-estimate.md) of minimax weight learning, taken with the policy $\pi_e$, the initial weights $d_0$, the data weights $d_{\pi_b}$ and the mean rewards, are here

$$
L_{\mathrm w}(w,f)=\mathbb E_{d_{\pi_b}}\big[\gamma\,w(s,a)\,f(s',\pi_e)-w(s,a)\,f(s,a)\big]+(1-\gamma)\,\mathbb E_{s\sim d_0}\big[f(s,\pi_e)\big],
\qquad
R_{\mathrm w}[w]=\mathbb E_{d_{\pi_b}}\big[w(s,a)\,r\big]
$$

for $w,f:\mathcal X\to\mathbb R$. The [sample loss](minimax-weight-learning-sample-loss.md) $L_{\mathrm w,n}(w,f)$ and the [sample value estimate](minimax-weight-learning-sample-value-estimate.md) $R_{\mathrm w,n}[w]$ are the same expressions with $\mathbb E_n$ in place of $\mathbb E_{d_{\pi_b}}$; the term in $d_0$ is computed exactly.

**Estimator.** Given nonempty classes $\mathcal W$ (weights) and $\mathcal F$ (discriminators) of functions $\mathcal X\to\mathbb R$, the [worst squared violations](worst-squared-violation.md)

$$
\Phi(w)=\sup_{f\in\mathcal F}L_{\mathrm w}(w,f)^{2},
\qquad
\Phi_n(w)=\sup_{f\in\mathcal F}L_{\mathrm w,n}(w,f)^{2}
$$

are extended nonnegative reals, possibly $+\infty$. The population estimator $\hat w$ of the density ratio is any minimizer of $\Phi$ over $\mathcal W$, and the sample estimator $\hat w_n$ any minimizer of $\Phi_n$ over $\mathcal W$ for the given data; the off-policy estimate is $R_{\mathrm w,n}[\hat w_n]$. The sample estimator does not use $\pi_b$.

The source writes these as $\operatorname{arg\,min}_{w}\max_{f}$ without discussing existence. The page uses the supremum because the maximum over $\mathcal F$ need not be attained, and $\hat w$ (or $\hat w_n$) is defined when the infimum of $\Phi$ (of $\Phi_n$) over $\mathcal W$ is attained and finite. This holds, for example, when $\mathcal W$ and $\mathcal F$ are finite and nonempty, and in the linear case below when its matrix is nonsingular (for $\hat w$, the population matrix obtained by replacing $\mathbb E_n$ with $\mathbb E_{d_{\pi_b}}$).

Under the coverage condition $d_{\pi_e,\gamma}(s,a)\le C_w\,d_{\pi_b}(s,a)$ of the [discounted state-action density ratio](discounted-state-action-density-ratio.md), the true ratio is a zero of the loss: $L_{\mathrm w}(w_{\pi_e/\pi_b},f)=0$ for every $f$ (Uehara, Huang and Jiang, Lemma 1), so $\Phi(w_{\pi_e/\pi_b})=0$.

With $\gamma=0$ and the unit ball of a reproducing-kernel Hilbert space as $\mathcal F$, the method reduces to kernel mean matching. The same holds for the ball of any radius $c>0$, for which $\Phi$ is $c^2$ times as large and has the same minimizers. It can fail for the whole space, for which $\Phi$ takes only the values $0$ and $+\infty$ (derived here: $L_{\mathrm w}(w,\cdot)$ is linear): if no $w\in\mathcal W$ has $\Phi(w)=0$, then $\Phi$ is $+\infty$ on all of $\mathcal W$. When $\mathcal W$ and $\mathcal F$ are both the class of all linear functions $\phi^{\top}\alpha$ of a common feature map $\phi:\mathcal X\to\mathbb R^k$, with $\phi(s,\pi_e)$ taken componentwise, it gives a closed form related to LSTDQ (their Example 2): there $\Phi_n(\phi^{\top}\alpha)$ is $0$ when $\mathbb E_n[\phi(s,a)\phi(s,a)^{\top}-\gamma\phi(s',\pi_e)\phi(s,a)^{\top}]\,\alpha=(1-\gamma)\mathbb E_{s\sim d_0}[\phi(s,\pi_e)]$ and $+\infty$ otherwise, so when that matrix is nonsingular the closed-form $\alpha$ gives the unique minimizer.

## Depends on

- [Discounted state-action density ratio](discounted-state-action-density-ratio.md)
- [Loss of minimax weight learning](minimax-weight-learning-loss.md)
- [Value estimate of minimax weight learning](minimax-weight-learning-value-estimate.md)
- [Sample loss of minimax weight learning](minimax-weight-learning-sample-loss.md)
- [Sample value estimate of minimax weight learning](minimax-weight-learning-sample-value-estimate.md)
- [Worst squared violation over a class of discriminators](worst-squared-violation.md)

## Proof depends on

None. This page is a definition.

## Expansion

The loss comes from requiring $R_{\mathrm w}[w]=R_{\pi_e}=(1-\gamma)\mathbb E_{s\sim d_0}[Q^{\pi_e}(s,\pi_e)]$, where $Q^{\pi_e}$ is the [action value](../performance-difference-lemma/stoch-qvalue.md) of $\pi_e$, and replacing the reward by the Bellman equation $\mathbb E[r\mid s,a]=\mathbb E[Q^{\pi_e}(s,a)-\gamma Q^{\pi_e}(s',\pi_e)\mid s,a]$. The result is linear in the unknown $Q^{\pi_e}$, and $L_{\mathrm w}(w,f)$ measures the violation when $Q^{\pi_e}$ is replaced by a test function $f$. Under the coverage condition, for $w=w_{\pi_e/\pi_b}$ the violation vanishes for every $f$ because $\mathbb E_{d_{\pi_b}}[w_{\pi_e/\pi_b}\,g]=\mathbb E_{d_{\pi_e,\gamma}}[g]$ for every $g:\mathcal X\to\mathbb R$, and the occupancy is $d_{\pi_e,\gamma}(s,a)=d_{\pi_e,\gamma}(s)\,\pi_e(a\mid s)$, where the state marginal $d_{\pi_e,\gamma}(s)=\sum_{a}d_{\pi_e,\gamma}(s,a)$ satisfies the flow equation $d_{\pi_e,\gamma}(s')=(1-\gamma)d_0(s')+\gamma\sum_{s,a}d_{\pi_e,\gamma}(s,a)P(s'\mid s,a)$.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §4, Eqs. (5)–(10), Lemma 1, Example 2 and §4.2; formal version of Lemma 1 as Lemmas 11–12 in Appendix A.
