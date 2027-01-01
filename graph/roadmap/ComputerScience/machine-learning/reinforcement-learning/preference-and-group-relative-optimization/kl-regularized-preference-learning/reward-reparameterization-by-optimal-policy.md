# Reward reparameterization through the optimal policy

Let $X$ be a set of prompts, $Y$ a finite set of responses, $\beta \ne 0$ a real number, and $\pi_{\mathrm{ref}}$ a reference policy, that is, a probability distribution $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$ for every prompt $x$, with $\pi_{\mathrm{ref}}(y \mid x) > 0$ for all $x$ and $y$. For a reward $r : X \times Y \to \mathbb{R}$ let

$$Z_r(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}, \qquad \pi_r(y \mid x) = \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}}{Z_r(x)},$$

and for a policy $\pi$ with $\pi(y \mid x) > 0$ for all $x$ and $y$ let

$$r_\pi(x,y) = \beta \log \frac{\pi(y \mid x)}{\pi_{\mathrm{ref}}(y \mid x)}.$$

1. For every reward $r$, $\pi_r(y \mid x) > 0$ and

    $$r(x,y) = r_{\pi_r}(x,y) + \beta \log Z_r(x) \qquad \text{for all } x, y,$$

    so the reward $r_{\pi_r}$ is [equivalent](equivalent-reward-functions.md) to $r$.

2. Every equivalence class of rewards contains exactly one reward of the form $r_\pi$ with $\pi$ a policy such that $\pi(y \mid x) > 0$ for all $x, y$; in the class of $r$ it is $r_{\pi_r}$, the same for every member of the class.

3. For every policy $\pi$ with $\pi(y \mid x) > 0$ for all $x, y$, the function $Z_{r_\pi}$ is $1$ at every prompt, and $\pi_{r_\pi} = \pi$.

See [Optimal policy of KL-regularized reward maximization](optimal-policy-of-kl-regularized-rewards.md) for $\pi_r$ as a maximizer when $X$ is finite and $\beta > 0$.

## Remarks

The parameterization of rewards by policies through $r_\pi$ loses no reward class. This is the sense in which a language model is secretly a reward model: fitting a Bradley–Terry model over the rewards $r_\pi$ ranges over every reward class, while for $\beta > 0$ the KL-regularized optimal policy of the fitted reward is the fitted $\pi$, available without a reinforcement-learning loop; see the [DPO loss](direct-preference-optimization-loss.md). This is not part of the formal statement.

In the class of $r$, the reward $r_{\pi_r}$ is the only one whose partition function is $1$ at every prompt, which is how the reparameterization selects one member of each class. The positivity of $\pi$ is needed for $r_\pi$ to be a real-valued reward. This is not part of the formal statement.

## Proof sketch

The first identity follows from $\pi_r(y \mid x) Z_r(x) = \pi_{\mathrm{ref}}(y \mid x) e^{r(x,y)/\beta}$ by taking logarithms and multiplying by $\beta$, and $\beta \log Z_r(x)$ depends on $x$ only. Equivalent rewards $r$ and $r'$ have $\pi_r = \pi_{r'}$, so the map $r \mapsto r - \beta \log Z_r$ sends a whole class to the single reward $r_{\pi_r}$. For uniqueness, suppose $r_{\pi'}(x,y) = r_\pi(x,y) + f(x)$ for policies $\pi, \pi'$ with positive values. Then $\pi(y \mid x) e^{f(x)/\beta} = \pi'(y \mid x)$ for all $y$; summing over $y$ gives $e^{f(x)/\beta} = 1$, so $f = 0$ and the two rewards coincide. Finally $\pi_{\mathrm{ref}}(y \mid x) e^{r_\pi(x,y)/\beta} = \pi(y \mid x)$, and the sum over $y$ is $1$.

The proof uses [Equivalent rewards induce the same KL-regularized optimal policy](equivalent-rewards-give-equal-optimal-policies.md).

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), doi:10.52202/075280-2338, equation (5) (Section 4), Theorem 1 and equation (9) (Section 5.1), and Appendix A.6 of the supplementary material (Theorem 1 restated with the hypotheses $\pi_{\mathrm{ref}}(y \mid x) > 0$ and $\beta > 0$, and Proposition 1, uniqueness). [publisher page](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a85b405ed65c6477a4fe8302b5e06ce7-Abstract-Conference.html)
