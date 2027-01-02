# The indirect utility of an agent with psychological preferences

For an [agent with psychological preferences](agent-with-psychological-preferences.md) with action space $A$ and reduced utility $u(a, \nu)$, the *indirect utility* at a belief $\nu$ is

$$
U(\nu) = \sup_{a \in A} u(a, \nu) .
$$

See [optimal information policies](optimal-information-policy.md) and [behaviorally information-loving agents](behaviorally-information-loving-agent.md) for its use.

## Remarks

At a fixed belief $\nu$ the reduced utility is upper semicontinuous in the action and $A$ is compact and nonempty, so the supremum is attained and $U(\nu) = \max_{a \in A} u(a, \nu)$ is a real number. The maximizing action need not be unique. The function $U$ is upper semicontinuous on the space of beliefs. This is not part of the definition.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section I (reduced preferences and the indirect utility).
