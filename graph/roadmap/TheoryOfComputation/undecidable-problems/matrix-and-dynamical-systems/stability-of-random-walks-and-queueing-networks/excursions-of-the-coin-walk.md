# Excursions of the coin walk of a two-counter machine

Let $\mathcal M$ be a [two-counter machine with a halting state](two-counter-machines-with-a-halting-state.md) with $m$ states and halting time $T \in \{1, 2, \dots\} \cup \{\infty\}$. Let $(Q(t))_{t \ge 0}$ be the [Markov chain](constrained-homogeneous-random-walks.md) of its [coin walk](coin-walk-of-a-two-counter-machine.md) in $\mathbb Z_+^{m+5}$ started at the origin, with law $P_0$ and expectation $E_0$, and let $e_{m+3}$ be the $(m+3)$-th unit vector. Put

$$
\tau = \inf\{t \ge 1 : Q(t) = 0\}, \qquad \beta = \inf\{t \ge 1 : Q_{m+5}(t) = 0\},
$$

and $N = Q_{m+3}(\beta)$ when $\beta < \infty$. Then, $P_0$-almost surely, $\beta < \infty$, $N \le T$, $\tau = 3N + 3$, and for every integer $n \ge 1$ the number of times $t \in \{0, 1, \dots, \tau - 1\}$ with $Q(t) = n e_{m+3}$ is $1$ if $n \le N$ and $0$ if $n > N$. Moreover $P_0(N \ge n) = 2^{-n}$ for every integer $n$ with $1 \le n \le T$.

Consequently, with $2^{-\infty} = 0$,

$$
E_0[\tau] = 6 - 3 \cdot 2^{-T}, \qquad
E_0\bigl[\#\{0 \le t < \tau : Q(t) = n e_{m+3}\}\bigr] =
\begin{cases} 2^{-n} & \text{if } 1 \le n \le T, \\ 0 & \text{if } n > T. \end{cases}
$$

## Depends on

- [Two-counter machines with a halting state](two-counter-machines-with-a-halting-state.md)
- [Coin walk of a two-counter machine](coin-walk-of-a-two-counter-machine.md)
- [Markov chain of a constrained walk](constrained-homogeneous-random-walks.md)

## Proof depends on

- [Finite-dimensional distributions of a Markov chain](../../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md), for the probability of the path that performs $n$ steps of the machine

## Expansion

Compare with the excursions of the walks of Section 5 of Gamarnik's paper.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 5, in the numbering of arXiv:math/0204268v1 (not read; unverified), for walks that simulate counter machines interleaved with a Bernoulli process.

The statement and its proof are derived here.
