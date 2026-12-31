# Invariant measure of a Harris recurrent chain

Let $P$ be a Markov transition kernel on a measurable space $(\mathcal X,\mathcal B)$ with countably generated $\mathcal B$ whose chain is Harris recurrent. Then there is a nonzero $\sigma$-finite measure $\pi$ on $(\mathcal X,\mathcal B)$ that is invariant,

$$
\pi(A)=\int_{\mathcal X}P(x,A)\,\pi(dx)\qquad\text{for every }A\in\mathcal B,
$$

and every nonzero $\sigma$-finite invariant measure is a positive multiple of $\pi$.

Consequently the chain is positive Harris recurrent if and only if $\pi(\mathcal X)<\infty$, and then $\pi/\pi(\mathcal X)$ is its unique invariant probability measure.

## Depends on

- [Harris recurrence on a general state space](harris-recurrence-general-state-space.md)
- [Positive Harris recurrence](positive-harris-recurrence.md)

## Proof depends on

- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)
- [Nummelin splitting and regeneration of Harris chains](../../../../stochastic-processes/harris-chains-and-markov-potential-theory/nummelin-splitting-and-regeneration.md)

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 10 (§10.4), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- R. Douc, E. Moulines, P. Priouret, and P. Soulier, *Markov Chains*, Springer (2018), Chapter 10, [DOI:10.1007/978-3-319-97704-1](https://doi.org/10.1007/978-3-319-97704-1).
