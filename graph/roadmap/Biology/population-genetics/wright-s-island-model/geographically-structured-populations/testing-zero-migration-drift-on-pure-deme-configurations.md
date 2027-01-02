# Testing zero migration drift on pure deme configurations

Let $S$ be a nonempty finite set of demes and $Q=(q_{ij})$ a real rate matrix on $S$. For $i\ne j$, $q_{ij}$ is the backward jump rate from $i$ to $j$. For fixed real weights $w$ and allele frequencies $x\in[0,1]^S$, write

$$D_w(x)=\sum_{i\in S}w_i\sum_{j\ne i}q_{ij}(x_j-x_i)$$

for the migration drift of $\sum_i w_i x_i$. For $j\in S$, let $e_j$ have frequency one in deme $j$ and zero in every other deme. The following conditions are equivalent:

1. $D_w(x)=0$ for every $x\in[0,1]^S$.
2. $D_w(e_j)=0$ for every $j\in S$.
3. $w^{\mathsf T}Q=0$, that is, $\sum_{i\in S}w_iq_{ij}=0$ for every $j\in S$.

No irreducibility assumption is needed, and the weights may have either sign. When $w_i\ge 0$ for all $i$ and $\sum_i w_i=1$, the same test characterizes zero migration drift of the weighted allele frequency. With one deme every weight satisfies the three conditions.

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md): nonnegative off-diagonal rates and zero row sums.
- [Probability distribution on a finite state space](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/distribution.md): the special case of probability weights.

## Proof depends on

- [Drift coefficients of a weighted deme frequency](drift-coefficients-of-a-weighted-deme-frequency.md): the coefficient tested by each single-deme indicator.
- [Backward migration and conserved frequencies](backward-migration-and-conserved-frequencies.md): the discrete-time conservation criterion for $I+hQ$, where $I$ is the identity matrix and $h>0$ is small enough to make the step stochastic.

## Expansion

Isolate the test by single-deme indicators from the comparison with discrete-time conservation.

## Sources

- T. Nagylaki, [The strong-migration limit in geographically structured populations](https://doi.org/10.1007/BF00275916), J. Math. Biol. 9 (1980), 101–114 (not read; unverified), for the backward migration matrix in the discrete-time problem only. The continuous-time zero-drift criterion is derived here.
