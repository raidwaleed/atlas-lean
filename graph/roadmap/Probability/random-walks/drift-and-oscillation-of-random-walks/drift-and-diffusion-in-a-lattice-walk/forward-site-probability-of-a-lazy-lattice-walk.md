# Forward site probability of a lattice walk with possible holding

Consider the Markov walk on $h\mathbb Z$ with $h>0$ and time step $\tau>0$. From each site it moves left with probability $q_L$, right with probability $q_R$, and otherwise stays there, where $q_L,q_R\ge0$ and $q_L+q_R\le1$. Let $p_n^m$ be the probability at $nh$ after $m$ steps. Then

$$p_n^{m+1}=q_Rp_{n-1}^{m}+(1-q_L-q_R)p_n^{m}+q_Lp_{n+1}^{m}.$$

## Proof sketch

The proof uses:

- [Chapman–Kolmogorov equations, forward (law) form](../../../markov-chains/chapman-kolmogorov-equations/map-eq-bind-pow.md): specialize the one-step transition on the integer lattice to the singleton target; only its two neighbors and the target itself can contribute.

## Remarks

The statement uses:

- [Probability mass function on $\mathbb{Z}^d$](../../../distributions/discrete/convolution-of-discrete-log-concave-distribution/is-probability-mass-function.md): use $d=1$ and label site $nh$ by the integer $n$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=124), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.A, forward update (3.A.1), p. 114.
