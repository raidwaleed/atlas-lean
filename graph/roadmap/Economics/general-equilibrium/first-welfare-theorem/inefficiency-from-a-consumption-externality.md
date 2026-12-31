# A consumption externality can make a competitive equilibrium Pareto inefficient

In an [exchange economy with allocation-dependent preferences](exchange-with-allocation-dependent-utilities.md), agents $A$ and $B$ consume two goods and have endowments $e_A=(1,0)$ and $e_B=(0,1)$. For an allocation $x=(x_A,x_B)$ of nonnegative bundles, write $x_{ik}$ for agent $i$'s quantity of good $k$. The utilities are

$$
u_A(x)=x_{A1}+x_{A2}, \qquad u_B(x)=x_{B1}+x_{B2}-3x_{A2}.
$$

Agent $B$'s ranking of allocations depends on $A$'s consumption of good 2, not just on $B$'s own bundle.

At prices $p=(1,1)$, the allocation $x_A=(0,1)$, $x_B=(1,0)$ is a [competitive equilibrium with this externality](equilibrium-with-consumption-externalities.md). Both markets clear. Each agent's bundle costs the full endowment value of $1$ and maximizes that agent's utility over the budget set with the other bundle fixed.

The utility pair of the equilibrium allocation $x$ in the order $(A,B)$ is $(1,-2)$. The [feasible](is-feasible.md) allocation $y_A=(1,0)$, $y_B=(0,1)$ has the utility pair $(1,1)$, so it leaves $A$'s utility unchanged and raises $B$'s. Hence $x$ is not [Pareto efficient](pareto-efficiency-with-externalities.md).

## Proof sketch

By [Membership in a nonnegative budget set](../../consumer-theory/budget-sets/mem-nonneg-budget-set.md), the budget set of each agent at the prices $(1,1)$ consists of the bundles $z \ge 0$ with $z_1+z_2 \le 1$. With the other bundle fixed, each agent's utility of a bundle $z$ is $z_1+z_2$ plus a constant, and $z_1+z_2=1$ at both equilibrium bundles.

## Sources

- ATLAS, *Examples where a competitive equilibrium is not Pareto optimal* (revision `752a224cc55d`, externality example, line 3), for the example's economy and conventions only. The result is derived here from the definitions and the linked results; no external source is followed.
