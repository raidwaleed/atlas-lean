# Equivalent rewards induce the same KL-regularized optimal policy

Let $X$ be a set of prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, that is, a probability distribution $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$ for every prompt $x$, and $\beta$ a real number. For a reward $r : X \times Y \to \mathbb{R}$ let

$$Z_r(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}, \qquad \pi_r(y \mid x) = \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}}{Z_r(x)},$$

with $t/0 = 0$, so that $\beta = 0$ gives $\pi_r = \pi_{\mathrm{ref}}$. Let $r'$ be a reward [equivalent](equivalent-reward-functions.md) to $r$, that is, $r'(x,y) = r(x,y) + f(x)$ for all $x$ and $y$ and some function $f : X \to \mathbb{R}$. Then

$$\pi_{r'}(y \mid x) = \pi_r(y \mid x) \qquad \text{for all } x \in X,\ y \in Y.$$

See [Optimal policy of KL-regularized reward maximization](optimal-policy-of-kl-regularized-rewards.md) for $\pi_r$ as a maximizer when $X$ is finite and $\beta > 0$.

## Remarks

Let $X$ be finite, $\rho$ a probability distribution on $X$ and $\beta > 0$. For every policy, the [KL-regularized reward objective](kl-regularized-reward-maximization.md) with reward $r'$ is the objective with reward $r$ plus the constant $\mathbb{E}_{x \sim \rho} f(x)$, which does not depend on the policy. This is not part of the formal statement.

The policy $\pi_r$ depends only on the equivalence class of $r$. So to find it, as in [direct preference optimization](direct-preference-optimization-loss.md), it suffices to recover any member of the class of $r$. This is not part of the formal statement.

## Proof sketch

One has $Z_{r'}(x) = e^{f(x)/\beta} Z_r(x)$, and the factor $e^{f(x)/\beta}$ cancels in $\pi_{r'}(y \mid x) = \pi_{\mathrm{ref}}(y \mid x) e^{r'(x,y)/\beta}/Z_{r'}(x)$.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), doi:10.52202/075280-2338, Lemma 2 (Section 5.1), with proof in Appendix A.5 of the supplementary material. [publisher page](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a85b405ed65c6477a4fe8302b5e06ce7-Abstract-Conference.html)
