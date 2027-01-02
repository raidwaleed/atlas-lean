# Inverse-squared-gap complexity of best-arm identification

Let $K \ge 1$ be an integer, consider a [stochastic bandit](../multi-armed-bandits/canonical-bandit-model/stochastic-bandit.md) with
$K$ arms whose [means](../multi-armed-bandits/canonical-bandit-model/mean.md) are $\mu_1, \dots, \mu_K$, with
[largest mean](../multi-armed-bandits/canonical-bandit-model/max-mean.md) $\mu^* = \max_i \mu_i$, and fix an arm $b$. An arm
whose reward law has no finite first moment has mean $0$ by convention. Let $\Delta_i = \mu^* - \mu_i$ for $i \ne b$, and let
$\Delta_b = \min_{i \ne b} \Delta_i$ be the smallest of these gaps, with $\Delta_b = 0$ if $K = 1$. The complexity relative to
$b$ is

$$
H_1 = \sum_{i=1}^{K} \frac{1}{\Delta_i^2},
$$

where a term with $\Delta_i = 0$ is read as $0$.

## Remarks

If $K \ge 2$ and $\mu_i < \mu_b$ for every $i \ne b$, so that $b$ is the only arm of largest mean, then $\Delta_i > 0$ for every arm $i$, and no term is read by the convention. This is not part of the formal statement.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, "Best arm identification in multi-armed bandits", in *COLT 2010, the 23rd Conference on Learning Theory*, Haifa, 2010; the version read is the authors' copy, whose pages are used here, <http://sbubeck.com/COLT10_ABM.pdf>: Section 2, the unique optimal arm $i^*$, the gaps $\Delta_i$ and the convention for $\Delta_{i^*}$ (p. 2), and the definition of $H_1$ (p. 3).
