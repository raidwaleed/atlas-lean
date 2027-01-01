# Poisson construction of finite interacting particle systems

Let $\Lambda$ be a finite set of sites and $S$ a finite nonempty set of local states with a fixed linear order and the discrete σ-algebra; the configurations $S^\Lambda$ carry the product σ-algebra. Write $\eta^{x,s}$ for the configuration obtained from $\eta\in S^\Lambda$ by replacing its value at $x$ by $s$. For $s\ne\eta(x)$ let $c_x(\eta,s)\ge0$. Define the matrix $Q$ on $S^\Lambda$ by

$$
Q(\eta,\eta^{x,s})=c_x(\eta,s)\quad(s\ne\eta(x)),
$$

with all other off-diagonal entries zero and each row summing to zero.

Let $\bar c>0$ with $\sum_{s\ne\eta(x)}c_x(\eta,s)\le\bar c$ for every $x,\eta$. On a probability space take a measurable random initial configuration $\eta_0$, a [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md) $N_x$ of rate $\bar c$ for each site $x$ (its clock), and a mark $U_{x,n}$ uniform on $[0,1]$ for each site $x$ and each integer $n\ge0$, such that $\eta_0$, the processes $N_x$ and the marks $U_{x,n}$ are all independent. The number of rings of the clock of $x$ up to and including time $t$ is $\tilde N_x(t)=\inf_{u>t}N_x(u)$.

For $\eta\in S^\Lambda$, a site $x$ and $u\in\mathbb R$, the update of $\eta$ at $x$ with mark $u$ is $\eta^{x,s}$ if some $s\ne\eta(x)$ satisfies

$$
a_s\le u\lt a_s+\frac{c_x(\eta,s)}{\bar c},\qquad a_s=\sum_{s'\lt s,\ s'\ne\eta(x)}\frac{c_x(\eta,s')}{\bar c},
$$

and $\eta$ otherwise. These half-open intervals are disjoint, so at most one $s$ qualifies.

A process $(X_t)_{t\ge0}$ with values in $S^\Lambda$ follows the construction if almost surely:

- $X_0=\eta_0$;
- $X_t=X_r$ whenever $r\le t$ and no clock rings in $(r,t]$, that is, $\tilde N_x(t)=\tilde N_x(r)$ for every $x$;
- whenever $r\le t$ and there is exactly one ring in $(r,t]$, a ring of the clock of $x$ that follows $n$ earlier ones (so $\tilde N_x(r)=n$, $\tilde N_x(t)=n+1$ and $\tilde N_y(t)=\tilde N_y(r)$ for $y\ne x$), $X_t$ is the update of $X_r$ at $x$ with mark $U_{x,n}$.

Then $Q$ is a [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md), a process following the construction exists, and every such process $X$ satisfies:

1. Almost surely the path of $X$ is right-continuous with left limits, for the discrete topology on $S^\Lambda$.
2. The law of $X$ on the paths $[0,\infty)\to S^\Lambda$, with the product σ-algebra, is the [path law](../stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md) of the chain with rate matrix $Q$ and initial law $\eta\mapsto P(\eta_0=\eta)$: the mixture, with these weights, of the laws of the [paths](ctmc-path.md) started at $\eta$. In particular, the law of $X$ is determined by $Q$ and the law of $\eta_0$.
3. If all update rates $c_x(\eta,s)$, $s\ne\eta(x)$, are zero, which includes the case of no sites, then almost surely $X_t=\eta_0$ for every $t\ge0$.

Every Markov chain on $S^\Lambda$ with rate matrix $Q$ and the initial law of $\eta_0$ has the law in item 2, whether or not it is built from clocks and marks, by [Uniqueness in law of a finite continuous-time Markov chain](uniqueness-in-law-of-a-finite-continuous-time-markov-chain.md).

## Remarks

In words, the update rule is this: at a ring of site $x$, the state $\eta$ just before the ring partitions an initial segment of $[0,1)$ into disjoint half-open intervals of lengths $c_x(\eta,s)/\bar c$, in the fixed order on $S$. A mark in the interval for $s$ updates the value at $x$ to $s$; all other marks leave the state unchanged.

## Proof sketch

A single-site change to a different value identifies both the changed site and the new value, so the off-diagonal entries are well defined. The clocks have finitely many rings on every bounded interval almost surely. There are no simultaneous rings almost surely: each clock has simple points, and, conditional on one clock, an independent clock has probability zero of ringing at any of its countably many times. Thus the updates define a path by chronological composition. Independent stationary increments of the clocks and independence of the marks show that the conditional law of future updates, given the past at a deterministic time, depends just on the current state.

Put $R=|\Lambda|\bar c$. In an interval of length $h$, there is exactly one ring, at a given site $x$, with probability $\bar c h e^{-Rh}$, while the probability of two or more rings is $O(h^2)$ by superposition. With just one ring the relevant mark interval has its specified length for the starting state. Consequently the transition matrix satisfies $P_h=I+hQ+O(h^2)$ entrywise; the diagonal follows from the row sums. The semigroup identity gives $P'_t=P_tQ$ with $P_0=I$, hence $P_t=e^{tQ}$. These are the canonical transition matrices; the same initial law and finite-dimensional distributions give the same path law on the coordinate σ-field.

The proof uses [Superposition of independent Poisson processes](../../../point-processes/poisson-processes/add.md), [The finite transition semigroup](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md) and [Finite-dimensional distributions of the constructed chain](ctmc-input-measure-real-ctmc-path-fdd.md).

## Sources

- J. M. Swart, [*A Course in Interacting Particle Systems*](https://arxiv.org/abs/1703.10007v1), §2.3, Proposition 2.5 (Poisson maps on a finite state space and their generator). The site clocks with marks give the finite specialization above.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985 (graphical construction).
