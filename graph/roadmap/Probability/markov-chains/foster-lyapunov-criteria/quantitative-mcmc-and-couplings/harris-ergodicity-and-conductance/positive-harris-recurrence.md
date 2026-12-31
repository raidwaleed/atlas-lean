# Positive Harris recurrence

Let $P$ be a Markov transition kernel on a measurable space $(\mathcal X,\mathcal B)$ with countably generated $\mathcal B$. Suppose that its chain is [Harris recurrent](harris-recurrence-general-state-space.md), for a [maximal irreducibility measure](maximal-irreducibility-measure.md) $\psi$. The chain is called **positive Harris recurrent** when it has an invariant probability measure, that is, a probability measure $\pi$ on $(\mathcal X,\mathcal B)$ with

$$
\pi(A)=\int_{\mathcal X}P(x,A)\,\pi(dx)\qquad\text{for every }A\in\mathcal B.
$$

See [Invariant measure of a Harris recurrent chain](invariant-measure-of-a-harris-recurrent-chain.md) for the uniqueness of $\pi$ and the description through the total mass of an invariant measure.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 10 (§10.4), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- R. Douc, E. Moulines, P. Priouret, and P. Soulier, *Markov Chains*, Springer (2018), Chapter 10, [DOI:10.1007/978-3-319-97704-1](https://doi.org/10.1007/978-3-319-97704-1).
