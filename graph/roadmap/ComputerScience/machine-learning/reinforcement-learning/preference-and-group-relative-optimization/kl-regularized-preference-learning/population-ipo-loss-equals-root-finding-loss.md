# Population IPO loss and root-finding loss for complementary preferences

Fix a prompt and suppress it from the notation. Let $Y$ be a finite set of responses, $\tau$ a real number, $\mu$ and $\pi_{\mathrm{ref}}$ probability distributions on $Y$ with $\pi_{\mathrm{ref}}(y) > 0$ wherever $\mu(y) > 0$, and $p^*(y \succ y')$ real preference weights that are complementary, $p^*(y' \succ y) = 1 - p^*(y \succ y')$ for all $y, y'$. Put $p^*(y \succ \mu) = \sum_{y'} \mu(y')\, p^*(y \succ y')$. For a probability distribution $\pi$ on $Y$ with $\pi(y) > 0$ wherever $\mu(y) > 0$, and $y, y'$ with $\mu(y) > 0$ and $\mu(y') > 0$, put

$$h_\pi(y, y') = \log \frac{\pi(y)\, \pi_{\mathrm{ref}}(y')}{\pi(y')\, \pi_{\mathrm{ref}}(y)}.$$

The root-finding loss $L$ and the population loss $L_{\mathrm{pop}}$ are the sums, over the pairs $(y, y')$ with $\mu(y) > 0$ and $\mu(y') > 0$,

$$L(\pi) = \sum_{y, y'} \mu(y)\, \mu(y') \Bigl(h_\pi(y, y') - \frac{p^*(y \succ \mu) - p^*(y' \succ \mu)}{\tau}\Bigr)^2,$$

$$L_{\mathrm{pop}}(\pi) = \sum_{y, y'} \mu(y)\, \mu(y') \Bigl(p^*(y \succ y') \Bigl(h_\pi(y, y') - \frac{1}{\tau}\Bigr)^2 + \bigl(1 - p^*(y \succ y')\bigr)\, h_\pi(y, y')^2\Bigr),$$

with $a/0 = 0$. Then for every such $\pi$

$$L_{\mathrm{pop}}(\pi) = L(\pi) + c, \qquad c = \sum_{y, y'} \mu(y)\, \mu(y') \Bigl(\frac{p^*(y \succ y')}{\tau^2} - \Bigl(\frac{p^*(y \succ \mu) - p^*(y' \succ \mu)}{\tau}\Bigr)^2\Bigr),$$

and the constant $c$ does not depend on $\pi$.

In the [IPO loss](identity-preference-optimization-loss.md), $\tau > 0$, $\mu$ is the behavior policy from which the two compared responses are drawn, $\pi_{\mathrm{ref}}$ is the reference policy, and $p^*(y \succ y') \in [0,1]$ is the probability that $y$ is preferred to $y'$; complementarity gives $p^*(y \succ y) = 1/2$. Let $y, y'$ be independent draws from $\mu$ and, given them, let $I(y,y') \in \{0,1\}$ have mean $p^*(y \succ y')$. Then

$$L_{\mathrm{pop}}(\pi) = \mathbb{E}\Bigl[\bigl(h_\pi(y, y') - \tau^{-1} I(y, y')\bigr)^2\Bigr],$$

so this expectation is equal to $L(\pi) + c$. This is not part of the formal statement.

See [Identity preference optimization loss](identity-preference-optimization-loss.md) for the two losses, written as expectations, when $\tau > 0$ and the weights are probabilities.

## Remarks

The population loss is built from Bernoulli preference samples. Since $c$ does not depend on $\pi$, $L_{\mathrm{pop}}$ and $L$ have the same minimizers among the policies that are positive on the support of $\mu$. This justifies minimizing a loss computed from sampled preferences: if the expectation is replaced by the average over a nonempty list of recorded comparisons, each counted in both orders, with $I = 1$ when the preferred response comes first and $I = 0$ otherwise, the result is the sampled IPO loss plus $1/(4\tau^2)$. The complementarity of preferences is implicit in the source, where $I(y,y')$ is $1$ exactly when $y$ is preferred to $y'$. This is not part of the formal statement.

The equality of the losses up to $c$ is in general not termwise. For $\tau > 0$, weights in $[0,1]$ and every $y$, the average over $y' \sim \mu$ of $p^*(y \succ y')/\tau - \bigl(p^*(y \succ \mu) - p^*(y' \succ \mu)\bigr)/\tau$ is $1/(2\tau)$. So the conditional expectations given $(y, y')$ of the two targets, $p^*(y \succ y')/\tau$ and $\bigl(p^*(y \succ \mu) - p^*(y' \succ \mu)\bigr)/\tau$, are not equal for all pairs. If $\mu$ is positive at exactly two responses, they differ by $1/(2\tau)$ for every pair $(y, y')$ of these two responses, $y = y'$ included. This is not part of the formal statement.

## Proof sketch

For $\tau = 0$ both losses are $\sum_{y,y'} \mu(y)\mu(y')\, h_\pi(y,y')^2$ and $c = 0$. Let $\tau \ne 0$, and let all sums run over responses with $\mu(y) > 0$. The terms $h_\pi(y,y')^2$ agree and the terms without $h_\pi$ give $c$, so it suffices to compare the cross terms $\sum_{y,y'} \mu(y)\mu(y')\, h_\pi(y,y')\, p^*(y \succ y')$ and $\sum_{y,y'} \mu(y)\mu(y')\, h_\pi(y,y') (p_y - p_{y'})$ with $p_y = p^*(y \succ \mu)$. Here $h_\pi(y,y') = a(y) - a(y')$ with $a(y) = \log \pi(y) - \log \pi_{\mathrm{ref}}(y)$. Moreover $\sum_{y'} \mu(y')\, p^*(y \succ y') = p_y$ and, by complementarity, $\sum_{y} \mu(y)\, p^*(y \succ y') = 1 - p_{y'}$ and $\sum_{y} \mu(y)\, p_y = 1/2$. Both cross terms then equal $\sum_{y} \mu(y)\, (2p_y - 1)\, a(y)$.

## Sources

- M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, Proceedings of the 27th International Conference on Artificial Intelligence and Statistics (AISTATS 2024), PMLR 238, Proposition 3 and its proof (Section 5.2), equations (13) and (16). [publisher page](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html)
