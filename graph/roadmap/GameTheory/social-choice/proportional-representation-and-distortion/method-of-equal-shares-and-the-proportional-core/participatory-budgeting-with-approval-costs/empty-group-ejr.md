# The empty group cannot supply an EJR witness

In a [participatory budgeting instance](participatory-budgeting-instance.md) with $n$ voters, ballots $A_i$, project set $P$, costs $c$ and budget $L$, take arbitrary real project utilities $u_i(p)$, real thresholds $\alpha(p)$ and a finite outcome $W\subseteq P$.

For the empty voter group $S$ and the empty comparison set $T$, no member $i\in S$ satisfies either EJR bound

$$
|A_i\cap W|\ge |T|,\qquad
\sum_{p\in W}u_i(p)\ge\sum_{p\in T}\alpha(p).
$$

The common-approval, utility and cost-share conditions all hold for these sets, with $0/0=0$ if $n=0$:

$$
T\subseteq A_i\quad(i\in S),\qquad
u_i(p)\ge\alpha(p)\quad(i\in S,\ p\in T),\qquad
\frac{\sum_{p\in T}c(p)}{L}\le\frac{|S|}{n}.
$$
