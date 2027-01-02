# A Markov transition on a countable state space is nonexpansive in the stationary norm

Let $P$ be the transition matrix of an irreducible, aperiodic Markov chain on a countably infinite set $S$. Here irreducibility means that each state can reach every other state, and aperiodicity means that for each $i$ the set of integers $n\ge1$ with $(P^n)_{ii}>0$ has greatest common divisor one. Suppose that the chain has a unique stationary probability $\pi$, that is, a unique probability on $S$ with $\sum_i\pi(i)P_{ij}=\pi(j)$ for all $j$, and that $\pi(i)>0$ for every $i\in S$. For $J:S\to\mathbb R$ put $\|J\|_D=\bigl(\sum_{i\in S}\pi(i)J(i)^2\bigr)^{1/2}\in[0,\infty]$.

If $\|J\|_D<\infty$, then the series $(PJ)(i)=\sum_{j\in S}P_{ij}J(j)$ converges absolutely for every $i\in S$, and

$$
\|PJ\|_D\le\|J\|_D.
$$

On a finite state space the [stationary norm](stationary-norm-nonexpansiveness.md) satisfies the same inequality for every stationary probability, with an exact formula for the loss.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Markov chain with respect to a filtration](../../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)

## Proof depends on

- [Jensen's inequality](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md), for each row of $P$
- [Tonelli's theorem for iterated integrals](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for $\sum_i\pi(i)\sum_jP_{ij}J(j)^2=\sum_j\pi(j)J(j)^2$, which is finite; as every $\pi(i)$ is positive, each inner sum is finite

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §III-A, p. 677 (norm), Assumption 1, part 1, p. 679 (chain), and §V, Lemma 1, p. 680 (inequality).
