# Additive EJR in participatory budgeting

Consider a [participatory budgeting instance](participatory-budgeting-instance.md) with finitely many voters and project set $P$. Let voter $i$ assign arbitrary real utilities $u_i(p)$ to projects and set $u_i(W)=\sum_{p\in W}u_i(p)$ for finite $W\subseteq P$.

Such a set $W$, feasible or not, satisfies *additive extended justified representation* (EJR) if for every $\alpha:P\to[0,1]$, every finite $T\subseteq P$ and every [$(\alpha,T)$-cohesive group](budget-alpha-cohesive-group.md) $S$, some $i\in S$ satisfies

$$
u_i(W)\ge\sum_{p\in T}\alpha(p).
$$

The groups tested are nonempty, can cover the cost of $T$ with their proportional share of the budget and meet all the thresholds on $T$ member by member. With no voters the test is vacuous.

## Sources

Source: D. Peters, G. Pierczyński and P. Skowron, *Proportional Participatory Budgeting with Additive Utilities* (not read; unverified).

arXiv:2008.13276v2, §3.1, Definition 4 (not read; unverified).
