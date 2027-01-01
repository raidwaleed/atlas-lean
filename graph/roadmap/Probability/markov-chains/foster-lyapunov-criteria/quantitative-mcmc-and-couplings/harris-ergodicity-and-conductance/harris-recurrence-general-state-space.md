# Harris recurrence on a general state space

Let $(\mathcal X,\mathcal B)$ be a measurable space with countably generated $\mathcal B$, let $P$ be a Markov transition kernel on it, and let $\mathbb P_x$ be the law of the [Markov chain](../../../construction-of-markov-chains/markov-chain-measure.md) $(X_n)_{n\ge0}$ with $X_0=x$ and transition kernel $P$. Let $\psi$ be a [maximal irreducibility measure](maximal-irreducibility-measure.md) of the chain. For $A\in\mathcal B$ let $\eta_A$ be the [number of visits](number-of-visits-to-a-set.md) to $A$, the number of times $n\ge1$ with $X_n\in A$. The chain is called **Harris recurrent** when, for every $A\in\mathcal B$ with $\psi(A)>0$ and every $x\in\mathcal X$,

$$
\mathbb P_x(\eta_A=\infty)=1.
$$

See [Harris recurrence and almost surely finite return times](harris-recurrence-and-finite-return-times.md) for a criterion with the first return, [Positive Harris recurrence](positive-harris-recurrence.md) for chains that also have an invariant probability measure, and [Invariant measure of a Harris recurrent chain](invariant-measure-of-a-harris-recurrent-chain.md).

## Remarks

The condition does not depend on the choice of $\psi$: two maximal irreducibility measures of one chain are absolutely continuous with respect to each other, so they have the same sets of positive measure. This remark is not part of the definition.

The condition is asked at every starting state $x$. This rules out null sets of transient initial conditions, that is, $\psi$-null sets of states from which some $A\in\mathcal B$ with $\psi(A)>0$ is visited only finitely often with positive probability. This is not part of the definition.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 4 (§4.2), Chapter 9 (§9.1, Theorem 9.1.4), and Chapter 10 (§10.4), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- R. Douc, E. Moulines, P. Priouret, and P. Soulier, *Markov Chains*, Springer (2018), Chapter 10, [DOI:10.1007/978-3-319-97704-1](https://doi.org/10.1007/978-3-319-97704-1).
