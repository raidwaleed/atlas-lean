# When an information policy is more informative than another

Let $\Theta$ be a compact metrizable space, $\Delta \Theta$ the space of beliefs on $\Theta$ with the weak topology, $\mu \in \Delta \Theta$, and $p, q \in \mathcal R(\mu)$ two [information policies](information-policies.md) with the same prior $\mu$, which need not have full support. The support $\operatorname{supp}(q)$ is the set of beliefs of which every neighborhood has positive probability under $q$.

The policy $p$ is called *more informative* than $q$, written $p \succeq_B q$, when there are information policies $r_t \in \mathcal R(t)$, one for each belief $t \in \operatorname{supp}(q)$, such that $t \mapsto r_t(S)$ is measurable on $\operatorname{supp}(q)$ and

$$
p(S) = \int_{\operatorname{supp}(q)} r_t(S)\, dq(t)
$$

for every Borel set $S \subseteq \Delta \Theta$.

See [psychologically information-loving agents](psychologically-information-loving-agent.md) and [behaviorally information-loving agents](behaviorally-information-loving-agent.md) for agents who like more informative policies.

## Remarks

The policy $r_t$ splits the belief $t$ into beliefs with mean $t$, so $p$ is also called a mean-preserving spread of $q$. The relation is weak: every policy is more informative than itself, with $r_t$ the unit mass at $t$. This is not part of the definition.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section I (Definition 1 and footnote 9 on the Blackwell order).
