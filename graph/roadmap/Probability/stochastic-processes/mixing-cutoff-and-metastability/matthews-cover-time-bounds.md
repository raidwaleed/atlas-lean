# Matthews' bounds on cover times

Let $(X_t)_{t\ge0}$ be an irreducible Markov chain in discrete time on a finite set $S$ with $|S|=n\ge2$. Write $\mathbb E_x$ for the expectation under the chain started at $x$, let $\tau_y=\min\{t\ge0:X_t=y\}$ for $y\in S$, with $\tau_y=\infty$ if $y$ is never visited, and let $t_{\mathrm{cov}}=\max_{y\in S}\tau_y$ be the cover time. Put

$$
t_{\mathrm{hit}}=\max_{x,y\in S}\mathbb E_x[\tau_y],
$$

and for $A\subseteq S$ with $|A|\ge2$ put

$$
t_{\min}^A=\min_{x,y\in A,\,x\ne y}\mathbb E_x[\tau_y].
$$

Let $H_k=\sum_{j=1}^{k}1/j$.

**Theorem (Matthews).** For every starting state $x\in S$,

$$
\mathbb E_x[t_{\mathrm{cov}}]\le t_{\mathrm{hit}}\,H_{n-1}.
$$

For every $A\subseteq S$ with $|A|\ge2$ and every starting state $x\in A$,

$$
\mathbb E_x[t_{\mathrm{cov}}]\ge t_{\min}^A\,H_{|A|-1}.
$$

See [Matthews' lower bound on cover times from a start outside the target set](matthews-lower-bound-from-an-outside-start.md) for starting states $x\notin A$.

## Remarks

Both bounds hold for every starting state $x\in S$ also when $(X_t)_{t\ge0}$ is an irreducible Markov chain in continuous time on $S$ with right-continuous paths, with $\tau_y=\inf\{t\ge0:X_t=y\}$: the arguments for discrete time apply. This is not part of the formal statement.

## Proof sketch

Let the chain start at $x$, and order the $n-1$ states other than $x$ uniformly at random, independently of the chain. Let $T_k$ be the first time at which the first $k$ states of this order have been visited, with $T_0=0$. For $1\le k\le n-1$, the $k$-th state is the last of the first $k$ to be visited with probability $1/k$. On this event the chain is at another state at time $T_{k-1}$, and by the strong Markov property the conditional expectation of $T_k-T_{k-1}$ is at most $t_{\mathrm{hit}}$; off this event $T_k=T_{k-1}$. Summing over $k$ gives the upper bound.

For the lower bound, let $x\in A$ and order the $|A|-1$ states of $A$ other than $x$ in the same way. For $1\le k\le|A|-1$, on the event that the $k$-th state is the last of the first $k$ to be visited, the chain is at another state of $A$ at time $T_{k-1}$, and the conditional expectation of $T_k-T_{k-1}$ is at least $t_{\min}^A$. Summing over $k$ bounds from below the expected time to visit all of $A$, which is at most $\mathbb E_x[t_{\mathrm{cov}}]$.

## Sources

- P. Matthews, Covering problems for Markov chains, Annals of Probability 16 (1988), 1215-1228, <https://doi.org/10.1214/aop/1176991686>.
- D. A. Levin and Y. Peres, Markov Chains and Mixing Times, 2nd ed., American Mathematical Society (2017), Chapter 11, Theorem 11.2, <https://doi.org/10.1090/mbk/107>.
