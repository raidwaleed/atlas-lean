# Series for the expected discounted transition cost on a countable state space

Let $(i_t)_{t\ge0}$ be an irreducible, aperiodic Markov chain on a countably infinite set $S$ with transition matrix $P$, whose unique stationary probability $\pi$ is positive at every state. Here irreducibility means that each state can reach every other state, and aperiodicity means that for each $i$ the set of integers $n\ge1$ with $(P^n)_{ii}>0$ has greatest common divisor one. Use the [stationary norm](stationary-norm-nonexpansiveness-on-a-countable-state-space.md) $\|J\|_D=\bigl(\sum_{i\in S}\pi(i)J(i)^2\bigr)^{1/2}$. Fix a discount $0<\gamma<1$ and real transition costs $g:S\times S\to\mathbb R$ with $\sum_{i,j}\pi(i)P_{ij}g(i,j)^2<\infty$. Let $\bar g(i)=\sum_jP_{ij}g(i,j)$, write $\mathbb E_i$ for the expectation along the chain started at $i$, and set

$$
J^*(i)=\mathbb E_i\left[\sum_{t=0}^{\infty}\gamma^t g(i_t,i_{t+1})\right].
$$

This expectation is well defined and finite for every starting state $i$, although $g$ need not be bounded. Moreover $\|J^*\|_D<\infty$ and

$$
J^*=\sum_{k=0}^{\infty}\gamma^kP^k\bar g,
$$

with convergence at every state and in the norm $\|\cdot\|_D$. The same statement holds on a finite nonempty state space, where the series is the discounted value on the page of the [λ-return operator](lambda-return-resolvent.md).

## Depends on

- [A Markov transition on a countable state space is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness-on-a-countable-state-space.md), for the norm
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Markov chain with respect to a filtration](../../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)

## Proof depends on

- [A Markov transition on a countable state space is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness-on-a-countable-state-space.md), giving $\|\gamma^kP^k\bar g\|_D\le\gamma^k\|\bar g\|_D$
- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md), for the same bound on a finite state space
- [Chapman–Kolmogorov equations, forward (law) form](../../../../../../Probability/markov-chains/chapman-kolmogorov-equations/map-eq-bind-pow.md), for $\mathbb E_i[g(i_k,i_{k+1})]=(P^k\bar g)(i)$
- [Jensen's inequality](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md), for $\|\bar g\|_D<\infty$
- [Tonelli's theorem for iterated integrals](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the chain with the initial law $\pi$: $\sum_i\pi(i)\,\mathbb E_i\bigl[\sum_t\gamma^t|g(i_t,i_{t+1})|\bigr]<\infty$, so each inner expectation is finite because $\pi(i)>0$
- [Fubini's theorem for iterated integrals](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the series identity at each state
- [Tail of a geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Fatou's lemma](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md), for the sum over $S$ weighted by $\pi$: the partial sums converge to $J^*$ at every state, so $\|J^*\|_D\le\sum_k\gamma^k\|P^k\bar g\|_D\le\|\bar g\|_D/(1-\gamma)$, and the same bound for the tails gives convergence in $\|\cdot\|_D$

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §II, p. 676 (discounted cost), Assumption 1, p. 679 (chain and costs), and §V, Lemma 2, p. 680 (finiteness and series).
