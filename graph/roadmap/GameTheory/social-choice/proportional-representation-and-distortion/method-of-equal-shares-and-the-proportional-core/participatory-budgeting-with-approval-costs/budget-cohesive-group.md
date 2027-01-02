# Cohesive groups for approval ballots in participatory budgeting

Consider a [participatory budgeting instance](participatory-budgeting-instance.md) with $n$ voters in $N$, ballots $A_i$, project set $P$, positive costs $c(p)$ and positive budget $L$. Fix a finite comparison set $T\subseteq P$.

A group $S\subseteq N$ is *$T$-cohesive* precisely when it is nonempty, every voter $i\in S$ approves every project in $T$, and its share of the electorate covers the share of the budget needed for $T$:

$$
\frac{|S|}{n}\ge \frac{\sum_{p\in T}c(p)}{L}.
$$

Even for $T=\varnothing$ the group must be nonempty. If $n=0$ no group qualifies.

## Sources

Source: D. Peters, G. Pierczyński and P. Skowron, *Proportional Participatory Budgeting with Additive Utilities* (not read; unverified).

arXiv:2008.13276v2, §3.1, Definition 3 (not read; unverified).
