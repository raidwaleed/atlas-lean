# Stationary law of the telegraph model with segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, let $s_u, k, d_m > 0$ and $s_b, r, d \ge 0$. Then the Markov chain $(n_0, n_1, \dots, n_L, n)$ on $\{0,1\} \times \mathbb Z_{\ge 0}^{L+1}$ has exactly one stationary law. Under this law every coordinate has finite moments of all orders, and the generator applied to each coordinate and to each product of two centred coordinates has mean $0$.

See [Means and covariances of the promoter state and the counts in segmented elongation](means-and-covariances-in-segmented-elongation.md).

## Depends on

- [The telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md)

## Proof depends on

- [Mixed binomial process is a Poisson process](../../../../../Probability/point-processes/poisson-point-processes/map-apply-pi.md): the counts of a Poisson point process in disjoint sets.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

The proof builds the law from a stationary path of the promoter and Poisson initiations, and compares two copies of the chain for the uniqueness. A good expansion gives this construction, the uniqueness, and the mean of the generator each a page of its own.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2, stoichiometry Equation (1), for the model (not read; unverified), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674). The statement and its proof are derived here.
