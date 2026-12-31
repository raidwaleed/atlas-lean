# Harris recurrence and almost surely finite return times

Let $(\mathcal X,\mathcal B)$ be a measurable space with countably generated $\mathcal B$, let $P$ be a Markov transition kernel on it, and let $\mathbb P_x$ be the law of the [Markov chain](../../../construction-of-markov-chains/markov-chain-measure.md) $(X_n)_{n\ge0}$ with $X_0=x$ and transition kernel $P$. Let $\psi$ be a maximal irreducibility measure of the chain, and for $A\in\mathcal B$ let $\tau_A=\inf\{n\ge1:X_n\in A\}$, with $\inf\varnothing=\infty$. The chain is Harris recurrent if and only if

$$
\mathbb P_x(\tau_A<\infty)=1\qquad\text{for every }A\in\mathcal B\text{ with }\psi(A)>0\text{ and every }x\in\mathcal X.
$$

## Expansion

Infinitely many visits to $A$ give a finite return time. For the converse, apply the Markov property at the successive visits to $A$: after each visit the chain returns to $A$ with probability one, so for every $k$ it visits $A$ at least $k$ times with probability one. The Markov property is needed only at fixed times: on the event that the $k$th visit takes place at time $m$, the path after time $m$ is a chain started at $X_m$. The linked page on the strong Markov property assumes a standard Borel state space. Here $\mathcal B$ is only countably generated, so this step comes from the construction of $\mathbb P_x$: started at time $m$ from a given history, the trajectory after time $m$ has the law of the chain started at the last state, on any measurable space.

## Depends on

- [Harris recurrence on a general state space](harris-recurrence-general-state-space.md)
- [Maximal irreducibility measure of a Markov kernel](maximal-irreducibility-measure.md)
- [Return time of a path to a set](return-time-to-a-set.md)

## Proof depends on

- [Number of visits of a path to a set](number-of-visits-to-a-set.md)
- [Canonical Markov chain measure](../../../construction-of-markov-chains/markov-chain-measure.md)
- [The shifted trajectory of a Markov chain restarts from its last state](../../../construction-of-markov-chains/traj-map-shift-path-eq.md)

## Related topics

- [Strong Markov property for a.s.-finite stopping times](../../../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 9 (§9.1), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- R. Douc, E. Moulines, P. Priouret, and P. Soulier, *Markov Chains*, Springer (2018), Chapter 10, [DOI:10.1007/978-3-319-97704-1](https://doi.org/10.1007/978-3-319-97704-1).
