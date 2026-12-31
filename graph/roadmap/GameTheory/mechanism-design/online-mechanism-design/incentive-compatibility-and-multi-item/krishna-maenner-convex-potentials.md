# Krishna-Maenner convex potentials

Krishna and Maenner observed that in incentive-compatible mechanisms with multidimensional types and utilities convex in type, each agent's equilibrium utility is a convex potential whose subgradient includes the induced marginal utility of type, and whose gradient it is at almost every type; this determines utility from the allocation up to a constant and yields revenue equivalence.

**Setting.** There are $n\ge 1$ agents with independent types; agent $i$'s type set $T_i\subseteq\mathbb{R}^m$ is open and convex. For each outcome $x$ in a set $X$, agent $i$ has utility $w_i(x,t_i)-p$ with $w_i(x,\cdot)$ convex and differentiable. In a direct mechanism let $W_i(s_i\mid t_i)$ be the interim expected value $\mathbb{E}_{t_{-i}}[w_i(x(s_i,t_{-i}),t_i)]$ of reporting $s_i$, $P_i(s_i)$ the interim payment, assume that every $W_i(s_i\mid\cdot)$ is finite and differentiable on $T_i$ with gradient obtained under the expectation, and assume interim incentive compatibility with finite equilibrium utility

$$
U_i(t_i)=W_i(t_i\mid t_i)-P_i(t_i)=\sup_{s_i\in T_i}\bigl[W_i(s_i\mid t_i)-P_i(s_i)\bigr].
$$

**Theorem (Krishna and Maenner 2001).** For every agent $i$, $U_i$ is convex on $T_i$ and the vector $\nabla_{t}W_i(s_i\mid t)\big|_{s_i=t=t_i}$ is a subgradient of $U_i$ at $t_i$. Consequently, for all $t_i,t_i'\in T_i$,

$$
U_i(t_i)-U_i(t_i')=\int_0^1 \nabla_{t}W_i\bigl(\tau(\lambda)\mid t\bigr)\Big|_{t=\tau(\lambda)}\cdot(t_i-t_i')\,d\lambda,\qquad \tau(\lambda)=t_i'+\lambda(t_i-t_i'),
$$

so two incentive-compatible mechanisms with the same allocation rule give each agent interim utilities, and interim expected payments, differing only by a constant.

**Proof.** Each map $t\mapsto W_i(s_i\mid t)-P_i(s_i)$ is convex, so their supremum $U_i$ is convex and finite, hence continuous on the open convex set $T_i$. The map for $s_i=t_i$ touches $U_i$ from below at $t_i$, so its gradient there is a subgradient of $U_i$. A convex function on an open convex set is absolutely continuous on segments, with derivative along the segment equal to any subgradient selection dotted with the direction almost everywhere, which gives the integral formula.

**Remarks.**

- The assumption on the gradient of $W_i$ holds whenever $w_i(x(s_i,t_{-i}),t)$ has a finite expectation for all $s_i,t\in T_i$. By convexity the difference quotients of $w_i(x(s_i,t_{-i}),\cdot)$ at $t$ in a coordinate direction, with steps up to $h_0$ in absolute value, lie between the quotients for the steps $-h_0$ and $h_0$, which have finite expectations. So the partial derivatives can be taken under the expectation, and a convex function with all partial derivatives at a point is differentiable there.
- $U_i$ can have kinks, so in general it has only a subgradient at every type. At almost every type it is differentiable, and there its gradient is $\nabla_tW_i(s_i\mid t)\big|_{s_i=t=t_i}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Krishna and Maenner, Convex Potentials with an Application to Mechanism Design, Econometrica 69 (2001), 1113-1119](https://doi.org/10.1111/1468-0262.00233)
