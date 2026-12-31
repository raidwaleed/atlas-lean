# Satiation can make a Walrasian equilibrium Pareto inefficient

In a two-good [pure exchange economy](exchange-economy.md), agents $A$ and $B$ have endowments $e_A=(2,2)$ and $e_B=(0,0)$. Each agent evaluates only their own nonnegative bundle $z=(z_1,z_2)$, with utilities

$$
u_A(z)=\min(z_1,1)+\min(z_2,1), \qquad u_B(z)=z_1+z_2.
$$

Agent $A$ is satiated at every bundle $z \ge (1,1)$ coordinatewise: each such bundle attains the global maximum utility of $2$. The utility $u_A$ is not [locally nonsatiated](../../consumer-theory/local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md) on the nonnegative orthant.

For **every** price vector $p=(p_1,p_2)$ with $p_1>0$ and $p_2>0$, the allocation $x_A=(2,2)$, $x_B=(0,0)$ is a [Walrasian equilibrium](is-walrasian-equilibrium.md) allocation at $p$. Both markets clear and each agent maximizes utility over the nonnegative bundles whose cost is at most the value of that agent's endowment.

The equilibrium allocation is not [Pareto efficient](is-pareto-efficient.md). Its utility pair in the order $(A,B)$ is $(2,0)$. The [feasible](is-feasible.md) allocation $y_A=y_B=(1,1)$ is a Pareto improvement with utility pair $(2,2)$.

## Proof sketch

At positive prices the endowment of agent $B$ has value $0$, and by [Affordable quantities are bounded by wealth over price](../../consumer-theory/budget-sets/nonneg-budget-set-subset-icc.md) the only nonnegative bundle that $B$ can afford is $(0,0)$.

## Sources

- ATLAS, *Examples where a competitive equilibrium is not Pareto optimal* (revision `752a224cc55d`, satiation example, line 5), for the example's economy and conventions only. The result is derived here from the definitions and the linked results; no external source is followed.
