# The expected value of an information policy

Let $\Theta$ be a compact metrizable space, $\mu \in \Delta \Theta$ a belief, $p \in \mathcal R(\mu)$ an [information policy](information-policies.md) and $f : \Delta \Theta \to \mathbb{R}$ a Borel measurable function, the payoff at each belief. With $f^+ = \max(f, 0)$ and $f^- = \max(-f, 0)$, the *expected value* of $f$ under $p$ is the extended real number

$$
\int f\, dp = \int_{\Delta \Theta} f^+\, dp - \int_{\Delta \Theta} f^-\, dp \ \in [-\infty, \infty],
$$

with the convention $\infty - \infty = -\infty$.

See [optimal information policies](optimal-information-policy.md) and [psychologically information-loving agents](psychologically-information-loving-agent.md) for comparisons of such values.

## Remarks

If $f$ is $p$-integrable, this is the ordinary integral, a real number. If $f$ is bounded above, the first integral is finite, so the convention is not needed and the value is a real number or $-\infty$. The reduced utility $u(a, \cdot)$ of an [agent with psychological preferences](agent-with-psychological-preferences.md) at a fixed action, and his [indirect utility](indirect-utility-of-a-psychological-agent.md), are upper semicontinuous on the compact space $\Delta \Theta$, hence bounded above. This is not part of the definition.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section II (Definition 2) and Section III (optimal policies), where such expected values are compared. The convention for infinite values is an addition of this page.
