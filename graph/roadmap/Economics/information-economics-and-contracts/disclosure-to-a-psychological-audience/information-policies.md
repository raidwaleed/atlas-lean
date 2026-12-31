# Information policies

Let $\Theta$ be a compact metrizable space with its Borel sets, $\Delta \Theta$ the space of Borel probability measures on $\Theta$, called beliefs, with the weak topology and its Borel sets, and $\mu \in \Delta \Theta$. The belief $\mu$ need not have full support. An *information policy* with prior $\mu$ is a Borel probability measure $p$ on $\Delta \Theta$ with

$$
\int_{\Delta \Theta} \nu(S)\, dp(\nu) = \mu(S) \qquad \text{for every Borel set } S \subseteq \Theta .
$$

The set of all information policies with prior $\mu$ is written $\mathcal R(\mu)$.

See [policies that are more informative than others](more-informative-policies.md) for the order between them, and [optimal information policies](optimal-information-policy.md) for the choice of one for an [agent with psychological preferences](agent-with-psychological-preferences.md).

## Remarks

An information policy is a distribution of posterior beliefs whose mean is the prior. The unit mass at $\mu$ lies in $\mathcal R(\mu)$: the agent learns nothing. The distribution of the unit mass $\delta_\theta$ when $\theta$ is drawn from $\mu$ also lies in $\mathcal R(\mu)$: the agent learns the state. This is not part of the definition.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section I (the environment and information policies).

## Related topics

- [Bayesian persuasion with signals](../bayesian-persuasion/bayesian-persuasion-with-signals.md): Bayes-plausible distributions of posteriors, for finitely many states and finitely many posteriors.
