# Drift coefficients of a weighted deme frequency

Let $S$ be a nonempty finite set of demes. For distinct $i,j\in S$, let $q_{ij}\ge 0$ be the real rate at which a lineage in deme $i$ jumps back to deme $j$. Define the rate matrix $Q=(q_{ij})$ by completing each row with $q_{ii}=-\sum_{j\ne i}q_{ij}$.

For an allele frequency vector $x\in[0,1]^S$, take the migration component of the drift in deme $i$ to be

$$b_i(x)=\sum_{j\ne i}q_{ij}(x_j-x_i).$$

For any fixed real weights $w=(w_i)_{i\in S}$, the migration drift $D_w$ of $F_w(x)=\sum_i w_i x_i$ has the coefficient formula

$$D_w(x)=\sum_{i\in S}w_i b_i(x)=\sum_{j\in S}x_j c_j,\qquad c_j=\sum_{i\in S}w_i q_{ij}.$$

In particular, the coefficient of $x_j$ is the weighted rate into $j$ minus the weighted rate out of $j$ in the backward chain:

$$c_j=\sum_{i\ne j}w_i q_{ij}-w_j\sum_{i\ne j}q_{ji}.$$

For a single deme both sums are empty and the drift is zero.

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md): the row index is the current deme of the backward chain.

## Proof depends on

- [Diagonal of a rate matrix is minus the total jump rate](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/diag-eq.md): the term multiplying the local frequency in each row.

## Expansion

Distinguish the expression for a single deme's drift from the coefficients after weighting all demes.

## Sources

- T. Nagylaki, [The strong-migration limit in geographically structured populations](https://doi.org/10.1007/BF00275916), J. Math. Biol. 9 (1980), 101–114 (not read; unverified), for the discrete-time backward migration convention only. The continuous-time coefficient formula is derived here.
