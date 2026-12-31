# Linear Lyapunov function of the coin walk of a two-counter machine

Let $\mathcal M$ be a [two-counter machine with a halting state](two-counter-machines-with-a-halting-state.md) with $m$ states, and let $p(\Lambda, \Delta)$ be the transition probabilities of its [coin walk](coin-walk-of-a-two-counter-machine.md) in $\mathbb Z_+^{m+5}$. Let $w \in \mathbb Z_+^{m+5}$ have $w_{m+5} = 6$ and all other entries equal to $1$. Then for every nonempty $\Lambda \subseteq \{1, \dots, m + 5\}$

$$
\sum_{\Delta \in \{-1, 0, 1\}^{m+5}} (w^{\mathsf T} \Delta)\, p(\Lambda, \Delta) \le -1 ,
$$

so $w$ is a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) for the coin walk, with the constant $\gamma = 1$.

## Depends on

- [Two-counter machines with a halting state](two-counter-machines-with-a-halting-state.md)
- [Coin walk of a two-counter machine](coin-walk-of-a-two-counter-machine.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)

## Proof depends on

None.

## Expansion

Compare with the walks of Section 5 of Gamarnik's paper.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 3, in the numbering of arXiv:math/0204268v1 (not read; unverified), for linear Lyapunov functions.

The statement and its proof are derived here.
