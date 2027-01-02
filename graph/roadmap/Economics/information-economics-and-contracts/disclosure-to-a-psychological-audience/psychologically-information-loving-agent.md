# Psychologically information-loving agents

Take an [agent with psychological preferences](agent-with-psychological-preferences.md) with prior $\mu$, action space $A$ and reduced utility $u(a, \nu)$. He is called *psychologically information-loving* when, for every action $a \in A$ and all [information policies](information-policies.md) $p, q \in \mathcal R(\mu)$ such that $p$ is [more informative](more-informative-policies.md) than $q$,

$$
\int u(a, \cdot)\, dp \ \ge\ \int u(a, \cdot)\, dq .
$$

The action $a$ is the same on both sides. The integrals are [expected values](expected-value-of-an-information-policy.md), which may be $-\infty$.

See [psychologically information-averse](psychologically-information-averse-agent.md) and [psychologically information-neutral](psychologically-information-neutral-agent.md) agents for the other two attitudes, and [behaviorally information-loving agents](behaviorally-information-loving-agent.md) for the attitude of an agent who can choose his action after he is informed.

## Remarks

The inequality is weak, so an agent for whom equality always holds is both information-loving and information-averse in this sense. The word *psychologically* refers to a fixed action: information changes only what he believes, not what he does. This is not part of the definition.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section II (Definition 2).
