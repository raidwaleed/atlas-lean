# Cohesive groups for additive utilities in participatory budgeting

Consider a [participatory budgeting instance](participatory-budgeting-instance.md) with $n$ voters in $N$, project set $P$, positive costs $c(p)$ and positive budget $L$. Give each voter $i$ a real utility $u_i(p)$ for each project $p$.

For a function $\alpha:P\to\mathbb R$ and a finite set $T\subseteq P$, a group $S\subseteq N$ is *$(\alpha,T)$-cohesive* precisely when all of the following hold:

- $S$ is nonempty.
- $0\le\alpha(p)\le 1$ for every $p\in P$, including projects outside $T$.
- $|S|/n\ge (\sum_{p\in T}c(p))/L$.
- $u_i(p)\ge\alpha(p)$ for every $i\in S$ and every $p\in T$.

There are no such groups when $n=0$.

## Sources

Source: D. Peters, G. Pierczyński and P. Skowron, *Proportional Participatory Budgeting with Additive Utilities* (not read; unverified).

arXiv:2008.13276v2, §3.1, Definition 4 (not read; unverified).
