# Stationary relational contracts are limited by dynamic enforcement

In [relational contracts](relational-contracts-between-a-principal-and-an-agent.md), an effort schedule $e : \Theta \to \mathcal E$ with expected surplus

$$
s = \mathbb{E}_\theta[\mathbb{E}_y[y \mid e(\theta)] - c(e(\theta), \theta)]
$$

can be implemented by a bounded self-enforcing stationary contract if and only if $s \ge \bar s$ and there is a payment schedule $W : \Phi \to \mathbb{R}$ with

- (IC)

    $$
    e(\theta) \in \arg\max_e \mathbb{E}_y[W(\varphi) \mid e] - c(e, \theta)
    $$

    for $P$-almost every $\theta \in \Theta$, and

- (DE)

    $$
    \dfrac{\delta}{1 - \delta}(s - \bar s) \ge \sup_\varphi W(\varphi) - \inf_\varphi W(\varphi).
    $$

Here schedules are measurable, and a contract implements $e$ if the agent's effort is $e(\theta_t)$ at every date, almost surely on the equilibrium path. A contract is *bounded* if one bound holds for all salaries, contingent payments and effort costs that it prescribes, after every public history, for every offer and for every performance outcome, and if for each fixed offer its prescriptions are measurable in the public history and in $\theta_t$ or $\varphi_t$.

Boundedness, the condition $s \ge \bar s$ and the exception of a $P$-null set in (IC) are added here. Without boundedness the conditions are not necessary: a contract can answer another offer or effort with costs or payments of infinite expectation, and then the deviation to it is not admissible. If $\delta > 0$, the condition $s \ge \bar s$ follows from (DE); if $\delta = 0$, every constant $W$ satisfies (DE), but with $s < \bar s$ one party would get less than without trade. Self-enforcement compares expected payoffs, so it does not restrict the effort of a null set of types.

## Depends on

- [Stationary relational contracts are optimal](stationary-relational-contracts-are-optimal.md)

## Proof depends on

None.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section III, Theorem 3, with the proof in the Appendix. The source's proof combines the principal's and the agent's no-reneging constraints under reversion to the outside options.
