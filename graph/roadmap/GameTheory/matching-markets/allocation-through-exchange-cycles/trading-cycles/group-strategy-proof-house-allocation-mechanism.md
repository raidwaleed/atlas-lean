# Group strategy-proof house allocation mechanism

Let $I$ be a set of agents and $H$ a set of houses. Each agent $i$ has a strict preference $\succ_i$ over $H$, that is, a strict total order, with weak version $\succeq_i$. A *mechanism* $\varphi$ maps each profile $\succ$ of preferences to a one-to-one map $\varphi(\succ) : I \to H$; write $\varphi_i(\succ)$ for the house of agent $i$.

For a set $J \subseteq I$ and reports $\succ'_J$ of the agents in $J$, let $(\succ'_J, \succ_{-J})$ be the profile in which the agents in $J$ have the preferences $\succ'_J$ and all others those of $\succ$. The mechanism is **group strategy-proof** if no profile $\succ$, set $J \subseteq I$ and reports $\succ'_J$ give $\varphi_i(\succ'_J, \succ_{-J}) \succeq_i \varphi_i(\succ)$ for all $i \in J$ with $\varphi_j(\succ'_J, \succ_{-J}) \succ_j \varphi_j(\succ)$ for some $j \in J$.

See [Pareto-efficient house allocation mechanism](pareto-efficient-house-allocation-mechanism.md) and [House allocation and trading-cycles mechanisms](house-allocation-and-trading-cycles-mechanisms.md).

## Sources

- Marek Pycia and M. Utku Ünver, "Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12 (2017), 287–329, Section 2. <https://doi.org/10.3982/TE2201>
