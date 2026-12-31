# Nested-CES economy in standard form

Let $N$ and $F$ be nonnegative integers. The indices $0, 1, \dots, N$ stand for reproducible *producers*, where producer $0$ is final demand, and the indices $N+1, \dots, N+F$ stand for *factors*. A *CES economy in standard form* consists of:

- *input-output parameters* $\omega_{ij} \in [0, 1]$ for all indices $i, j$ from $0$ to $N+F$, such that
    - $\sum_{j=1}^{N+F} \omega_{ij} = 1$ for every producer $i$,
    - $\omega_{fj} = 0$ for every factor $f$ and every $j$,
    - $\omega_{0f} = 0$ for every factor $f$ (final demand buys no factor directly),
    - $\omega_{i0} = 0$ for every $i$;
- *elasticities of substitution* $\theta_i \in \mathbb{R}$ for all indices $i$, such that $\theta_i > 0$ and $\theta_i \ne 1$ for every producer $i$;
- *normalizing constants*, which are real numbers: $\bar y_i$ for the output of $i$, with $\bar y_i \ne 0$ for every producer $i$; $\bar x_{ij}$ for the input of $j$ used by $i$; and $\bar Y \ne 0$ for aggregate output.

The numbers $\theta_f$, $\bar y_f$ and $\bar x_{fj}$ for a factor $f$, and the numbers $\bar x_{ij}$ for a producer $i$, are not subject to any condition.

See [Output of a producer in a CES economy in standard form](output-of-a-producer-in-standard-form.md) for the technology of a producer. See [Feasible allocation of a CES economy in standard form](feasible-allocation-in-standard-form.md) for market clearing. See [Input-output matrix of prices and an allocation](input-output-matrix-of-an-allocation.md), [Leontief inverse of prices and an allocation](leontief-inverse-of-an-allocation.md) and [Input-output covariance under a producer's row](input-output-covariance.md) for the matrices and the covariance.

## Remarks

The source's claims beyond the statement above.

- *Aggregate output* $Y$ is given by $Y/\bar Y = y_0/\bar y_0$, where $y_0$ is the output of final demand.
- The source treats such an economy as an [efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md).

This is not part of the definition.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
