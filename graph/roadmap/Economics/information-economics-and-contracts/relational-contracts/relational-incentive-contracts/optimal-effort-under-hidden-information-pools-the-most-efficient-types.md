# Optimal effort under hidden information pools the most efficient types

Under the assumptions of [relational contracts with hidden information](relational-contracts-with-hidden-information.md), if production is possible under a bounded relational contract, the optimal effort schedule $e(\theta)$ among such contracts takes, after a change on a $P$-null set if necessary, one of three forms:

1. *pooling*: $e(\theta)$ is the same for all cost types;
2. *partial pooling*: for some $\hat\theta \in (\underline\theta, \bar\theta)$, $e(\theta)$ is constant on $[\underline\theta, \hat\theta]$, strictly decreasing on $(\hat\theta, \bar\theta]$ as long as it is positive, and $0$ from there on;
3. *first best*: $e(\theta) = e^{FB}(\theta)$ for all cost types.

In either of the first two cases, $e(\theta) < e^{FB}(\theta)$ for all $\theta$.

Here *bounded* is meant as for [dynamic enforcement](stationary-relational-contracts-are-limited-by-dynamic-enforcement.md). Production is possible if a bounded self-enforcing stationary contract exists, and the optimal schedule has the largest expected surplus among those that such contracts implement. Boundedness, the change on a null set and the possible zero effort in the second form are added here. Without boundedness the best effort can exceed $e^{FB}(\theta)$ for some types. If the density $p$ tends to $0$ at $\bar\theta$, the best effort can be $0$ for all types near $\bar\theta$.

## Depends on

- [Relational contracts with hidden information](relational-contracts-with-hidden-information.md)

## Proof depends on

None.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section III.A, Theorem 5, with the proof in the Appendix. The source's proof solves the optimal control problem with the (IC–DE) constraint of Theorem 4.
