# Approval EJR with unit project costs

Consider a [participatory budgeting instance](participatory-budgeting-instance.md) with $n$ voters, a finite project set $P$ and approval ballots $A_i\subseteq P$. Suppose every project costs one and the budget is a positive integer $k$. For project sets $W,T\subseteq P$ and voter groups $S$, the following hold:

1. $W$ is [feasible](feasible-budget-outcome.md) if and only if $|W|\le k$. In particular feasibility alone does not require a full $k$-member [committee](../../../computational-social-choice/approval-based-committee-elections.md).
2. $S$ is [$T$-cohesive](budget-cohesive-group.md) if and only if $S$ is nonempty, $T\subseteq A_i$ for every $i\in S$, and $|T|n\le k|S|$.
3. $W$ satisfies [approval EJR](budget-approval-ejr.md) if and only if for every integer $\ell\ge 0$ and every nonempty $S$ with $\ell n\le k|S|$ and $|\bigcap_{i\in S} A_i|\ge\ell$, some $i\in S$ has $|A_i\cap W|\ge\ell$.
4. If $n>0$, approval EJR implies [justified representation](../../../approval-based-committee-elections/provides-jr.md): every group $S$ with $n\le k|S|$ and a commonly approved project has a member who approves a project in $W$.

For $n=0$ there is no nonempty group to test in items 2 and 3.

## Sources

The statements with nonempty groups and the implication in item 4 are derived here.

Source: D. Peters, G. Pierczyński and P. Skowron, *Proportional Participatory Budgeting with Additive Utilities* (not read; unverified).

arXiv:2008.13276v2, §2, Committee elections, and §3.1, Definition 2 (not read; unverified).
