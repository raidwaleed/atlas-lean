# Preference probabilities in terms of the optimal policy

Let $X$ be a set of prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, that is, a probability distribution $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$ for every prompt $x$, $\beta \ne 0$ a real number, $r^* : X \times Y \to \mathbb{R}$ a reward, and

$$\pi^*(y \mid x) = \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{r^*(x,y)/\beta}}{Z(x)}, \qquad Z(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r^*(x,y)/\beta}.$$

1. Suppose the preferences $p^*$ are those of the [Bradley–Terry model](../bradley-terry.md) with reward $r^*$, $p^*(y_1 \succ y_2 \mid x) = \sigma(r^*(x,y_1) - r^*(x,y_2))$ for all $x$, $y_1$ and $y_2$, where $\sigma(t) = 1/(1 + e^{-t})$. Then for every prompt $x$ and all responses $y_1, y_2$ with $\pi_{\mathrm{ref}}(y_1 \mid x) > 0$ and $\pi_{\mathrm{ref}}(y_2 \mid x) > 0$,

    $$p^*(y_1 \succ y_2 \mid x) = \sigma\Bigl(\beta \log \frac{\pi^*(y_1 \mid x)}{\pi_{\mathrm{ref}}(y_1 \mid x)} - \beta \log \frac{\pi^*(y_2 \mid x)}{\pi_{\mathrm{ref}}(y_2 \mid x)}\Bigr).$$

2. For every prompt $x$, every $K \ge 0$, all responses $y_0, \dots, y_{K-1}$ with $\pi_{\mathrm{ref}}(y_k \mid x) > 0$ for every $k$, and every ranking $\tau$, the [Plackett–Luce](../plackett-luce.md) weight of $\tau$ with reward $r^*$ equals the one computed with $\beta \log\bigl(\pi^*(y_k \mid x)/\pi_{\mathrm{ref}}(y_k \mid x)\bigr)$ in place of $r^*(x, y_k)$ for every $k$.

See [Optimal policy of KL-regularized reward maximization](optimal-policy-of-kl-regularized-rewards.md) for $\pi^*$ as a maximizer when $X$ is finite and $\beta > 0$, and [Preferences that follow the Bradley–Terry model](../follows-bradley-terry.md) for preferences with a latent reward.

## Remarks

With a policy $\pi$ in place of $\pi^*$, positive at the compared responses, the right-hand sides are likelihoods of observed preferences in which the unknown is a policy instead of a reward. Maximizing them is maximum likelihood for a policy. For the Bradley–Terry probabilities and $\beta > 0$ this is the step from reward modeling to the [DPO loss](direct-preference-optimization-loss.md) on comparisons; the Plackett–Luce probabilities give a likelihood of rankings. This is not part of the formal statement.

## Proof sketch

If $\pi_{\mathrm{ref}}(y \mid x) > 0$, the formula for $\pi^*$ gives $r^*(x,y) = \beta \log(\pi^*(y \mid x)/\pi_{\mathrm{ref}}(y \mid x)) + \beta \log Z(x)$. The Bradley–Terry and Plackett–Luce probabilities depend only on reward differences between responses to the same prompt, so the term $\beta \log Z(x)$ cancels.

The proof uses [Bradley–Terry preferences as a logistic function of the reward difference](../bradley-terry-eq-sigmoid.md) and [Equivalent rewards induce the same Bradley–Terry and Plackett–Luce preferences](equivalent-rewards-give-equal-preferences.md).

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), doi:10.52202/075280-2338, Section 4, equations (5) and (6), and Appendices A.2 and A.3 of the supplementary material (Bradley–Terry and Plackett–Luce derivations). [publisher page](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a85b405ed65c6477a4fe8302b5e06ce7-Abstract-Conference.html)
