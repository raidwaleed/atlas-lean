# Maximal irreducibility measure of a Markov kernel

Let $(\mathcal X,\mathcal B)$ be a measurable space with countably generated $\mathcal B$, let $P$ be a Markov transition kernel on it, and let $\mathbb P_x$ be the law of the [Markov chain](../../../construction-of-markov-chains/markov-chain-measure.md) $(X_n)_{n\ge0}$ with $X_0=x$ and transition kernel $P$. For a nonzero measure $\varphi$ on $(\mathcal X,\mathcal B)$, the chain is **$\varphi$-irreducible** when, for every $A\in\mathcal B$ with $\varphi(A)>0$ and every $x\in\mathcal X$,

$$
\mathbb P_x(X_n\in A\text{ for some }n\ge1)>0.
$$

A nonzero $\sigma$-finite measure $\psi$ on $(\mathcal X,\mathcal B)$ is called a **maximal irreducibility measure** of the chain when the chain is $\psi$-irreducible and every nonzero $\sigma$-finite measure $\varphi$ for which the chain is $\varphi$-irreducible is absolutely continuous with respect to $\psi$.

See [Irreducibility, petite sets and aperiodicity](../../geometric-ergodicity-of-irreducible-chains/irreducibility-petite-sets-and-aperiodicity.md) for a notion of maximal irreducibility measure that asks for a probability measure.

## Remarks

The displayed probability is positive exactly when $P^n(x,A)>0$ for some $n\ge1$. This is not part of the definition.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 4 (§4.2), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
