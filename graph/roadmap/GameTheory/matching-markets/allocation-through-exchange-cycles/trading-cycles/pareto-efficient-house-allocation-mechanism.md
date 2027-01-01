# Pareto-efficient house allocation mechanism

Let $I$ be a set of agents and $H$ a set of houses. Each agent $i$ has a strict preference $\succ_i$ over $H$, that is, a strict total order, with weak version $\succeq_i$. A *matching* is a one-to-one map $\mu : I \to H$, and a *mechanism* $\varphi$ maps each profile $\succ$ of preferences to a matching $\varphi(\succ)$.

A matching $\mu$ is *Pareto efficient* at $\succ$ if no matching $\nu$ has $\nu(i) \succeq_i \mu(i)$ for all $i$ and $\nu(i) \succ_i \mu(i)$ for some $i$. A mechanism is **Pareto efficient** if, for every profile $\succ$, the matching $\varphi(\succ)$ is Pareto efficient at $\succ$.

See [Group strategy-proof house allocation mechanism](group-strategy-proof-house-allocation-mechanism.md) and [House allocation and trading-cycles mechanisms](house-allocation-and-trading-cycles-mechanisms.md).

## Sources

- Marek Pycia and M. Utku Ünver, "Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12 (2017), 287–329, Section 2. <https://doi.org/10.3982/TE2201>
