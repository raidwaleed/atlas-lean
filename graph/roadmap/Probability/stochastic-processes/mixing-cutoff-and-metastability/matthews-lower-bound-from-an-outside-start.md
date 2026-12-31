# Matthews' lower bound on cover times from a start outside the target set

Let $(X_t)_{t\ge0}$ be an irreducible Markov chain in discrete time on a finite set $S$, and let $A\subseteq S$ with $|A|\ge2$. With the notation $\mathbb E_x$, $\tau_y$, $t_{\mathrm{cov}}$, $t_{\min}^A$ and $H_k$ of [Matthews' bounds on cover times](matthews-cover-time-bounds.md), for every starting state $x\in S\setminus A$,

$$
\mathbb E_x[t_{\mathrm{cov}}]\ge t_{\min}^A\,H_{|A|-1}.
$$

## Depends on

- [Matthews' bounds on cover times](matthews-cover-time-bounds.md)

## Proof depends on

- [Matthews' bounds on cover times](matthews-cover-time-bounds.md)
- [Strong Markov property for a.s.-finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)

## Expansion

Let $\sigma$ be the first time at which the chain visits $A$. It is almost surely finite. By the strong Markov property at $\sigma$, the expected time from $\sigma$ until all of $A$ has been visited is an average over $a\in A$ of the same expected time for the chain started at $a$. For a start $a\in A$ the expected time to visit all of $A$ is at least $t_{\min}^A\,H_{|A|-1}$, by the argument for the lower bound in [Matthews' bounds on cover times](matthews-cover-time-bounds.md), and the time to visit all of $A$ is at most $t_{\mathrm{cov}}$.

- Compare the statement with the sources below: for which starting states do they state the lower bound?

## Sources

- P. Matthews, Covering problems for Markov chains, Annals of Probability 16 (1988), 1215-1228, <https://doi.org/10.1214/aop/1176991686>.
- D. A. Levin and Y. Peres, Markov Chains and Mixing Times, 2nd ed., American Mathematical Society (2017), Chapter 11, Theorem 11.2, <https://doi.org/10.1090/mbk/107>.
