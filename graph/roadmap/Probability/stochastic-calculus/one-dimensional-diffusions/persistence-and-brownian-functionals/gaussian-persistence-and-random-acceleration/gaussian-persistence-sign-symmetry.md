# Sign symmetry of persistence for centered Gaussian processes with continuous paths

Let $(X_t)_{t\ge0}$ be a real [Gaussian process](../../../../stochastic-processes/gaussian-processes/joint-gaussian-laws-at-finite-sets-of-times.md) on a probability space $(\Omega,\mathcal F,\mathbb P)$: for all finitely many times, the values of $X$ at these times have a joint Gaussian law, possibly degenerate. Suppose that $\mathbb E[X_t]=0$ for every $t\ge0$ and that almost every path $t\mapsto X_t$ is continuous on $[0,\infty)$. Let $T\ge0$, and let $P_X(T)$ be the [persistence probability](persistence-probability.md) of $X$ on $[0,T]$.

Then the event that $X_t\le0$ for every $t\in[0,T]$ is measurable up to a null set, and

$$
P_X(T)=\mathbb P\!\left(\sup_{0\le t\le T}X_t\le0\right)=\mathbb P\!\left(\inf_{0\le t\le T}X_t\ge0\right).
$$

The paths that are not continuous form a null set, so the values given to the supremum and the infimum on them do not matter. Stationarity is not assumed.

## Proof sketch

For a continuous path, being nonpositive on $[0,T]$ is the same as being nonpositive at the times of a dense sequence in $[0,T]$, and the same as having a nonpositive supremum on $[0,T]$. Since $X$ is centered, $X$ and $-X$ are Gaussian processes with the same means and the same covariances. They therefore have the same joint law at finitely many times, and so along the dense sequence. Hence the probability that $X$ stays nonpositive on $[0,T]$ equals the probability that $-X$ does, which is the probability that the infimum of $X$ on $[0,T]$ is nonnegative.

## Sources

- A. J. Bray, S. N. Majumdar, and G. Schehr, *Persistence and first-passage properties in nonequilibrium systems*, Adv. Phys. 62(3) (2013), 225–361, Section 2, [Taylor & Francis](https://doi.org/10.1080/00018732.2013.803819).
