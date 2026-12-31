# Additive EJR up to one project

Consider a [participatory budgeting instance](participatory-budgeting-instance.md) with finitely many voters and project set $P$. Give each voter $i$ real project utilities $u_i(p)$ and write $u_i(X)=\sum_{p\in X}u_i(p)$ for finite $X\subseteq P$.

A finite set $W\subseteq P$, feasible or not, satisfies *extended justified representation up to one project* if the following holds for every $\alpha:P\to[0,1]$, every finite $T\subseteq P$ and every [$(\alpha,T)$-cohesive group](budget-alpha-cohesive-group.md) $S$. Some member $i\in S$ must satisfy at least one of the two conditions:

- $u_i(W)\ge\sum_{p\in T}\alpha(p)$;
- for some $q\in P$, $u_i(W\cup\{q\})>\sum_{p\in T}\alpha(p)$.

The second inequality is strict. The project $q$ need not belong to $T$, and the augmented set need not be feasible. A group qualifies when it is nonempty, its budget share covers $T$ and every member meets every threshold on $T$. With no voters the requirement is vacuous.

## Sources

Source: D. Peters, G. Pierczyński and P. Skowron, *Proportional Participatory Budgeting with Additive Utilities* (not read; unverified).

arXiv:2008.13276v1, §3.1, Definition 4 (not read; unverified).
