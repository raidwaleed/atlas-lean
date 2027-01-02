# An agent with psychological preferences

Let $\Theta$, the set of states, and $A$, the set of actions, be nonempty compact metrizable spaces with their Borel sets. A *belief* is a Borel probability measure on $\Theta$. The space $\Delta \Theta$ of all beliefs carries the weak topology, in which $\nu_n \to \nu$ when $\int g\, d\nu_n \to \int g\, d\nu$ for every continuous $g : \Theta \to \mathbb{R}$, and its Borel sets.

An *agent with psychological preferences* consists of

- a prior belief $\mu \in \Delta \Theta$ of full support: every nonempty open subset of $\Theta$ has positive probability under $\mu$;
- a measurable utility $u : A \times \Theta \times \Delta \Theta \to \mathbb{R}$, where $u(a, \theta, \nu)$ is the agent's utility when he takes the action $a$, the state is $\theta$ and his belief is $\nu$, such that $\theta \mapsto u(a, \theta, \nu)$ is $\nu$-integrable for every $a \in A$ and every $\nu \in \Delta \Theta$.

His *reduced utility* is the function

$$
u(a, \nu) = \int_\Theta u(a, \theta, \nu)\, d\nu(\theta), \qquad a \in A,\ \nu \in \Delta \Theta,
$$

and it is required to satisfy at least one of two conditions:

- $(a, \nu) \mapsto u(a, \nu)$ is continuous on $A \times \Delta \Theta$; or
- $(a, \nu) \mapsto u(a, \nu)$ is upper semicontinuous on $A \times \Delta \Theta$ and $\Theta$ is finite.

See [the indirect utility](indirect-utility-of-a-psychological-agent.md) for the agent's best reduced utility at a belief, [information policies](information-policies.md) for what he can be told, [optimal information policies](optimal-information-policy.md) for the expert's problem, and [psychologically](psychologically-information-loving-agent.md) and [behaviorally](behaviorally-information-loving-agent.md) information-loving agents for his attitudes toward information.

## Remarks

The belief $\nu$ enters the reduced utility twice, as the distribution of the state and as an argument of the utility. The continuity condition is on the reduced utility, not on $u(a, \theta, \nu)$. The space $\Delta \Theta$ is again compact and metrizable. This is not part of the definition.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section I (the environment, footnote 5 on spaces, reduced preferences and the indirect utility, Definition 1 and footnote 9 on the Blackwell order), Section II (Definition 2) and Section III (optimal policies). Read in the published version.
