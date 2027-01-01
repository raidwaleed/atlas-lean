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

See [Output of a producer in a CES economy in standard form](output-of-a-producer-in-standard-form.md) for the technology of a producer. See [Feasible allocation of a CES economy in standard form](feasible-allocation-in-standard-form.md) for market clearing. See [Aggregate output of a CES economy in standard form](../aggregate-output-of-a-ces-economy-in-standard-form.md) for the quantity that $\bar Y$ normalizes. See [Input-output matrix of prices and an allocation](input-output-matrix-of-an-allocation.md), [Leontief inverse of prices and an allocation](leontief-inverse-of-an-allocation.md), [Input-output covariance under a producer's row](input-output-covariance.md) and [Input-output variance under a producer's row](../input-output-variance.md) for the matrices, the covariance and the variance.

## Remarks

The source's claims beyond the statement above.

- The source treats such an economy as an [efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md). If all normalizing constants and all technologies are positive and the technology of final demand is $1$, its technologies, final demand and factor supplies are as that page requires (derived here), since on nonnegative inputs all outputs are nonnegative with constant returns to scale. That page also assumes that a competitive equilibrium exists when all technologies are $1$, and that the equilibria it selects are efficient.
- Any nested-CES economy with finitely many goods, factors and aggregators, each aggregator with constant returns to scale, and a representative consumer can be put in this form by treating each CES aggregator as a producer, if every aggregator with at least two inputs of positive weight has a positive and finite elasticity of substitution different from $1$, and where this elasticity is less than $1$ all its inputs of positive weight are positive. The reason (derived here): for nonnegative inputs, which for $\theta < 1$ are positive where $a_j > 0$, an aggregator $b\bigl(\sum_{j:\,a_j>0} a_j x_j^{(\theta-1)/\theta}\bigr)^{\theta/(\theta-1)}$ with $b > 0$, $a_j \ge 0$ and $a = \sum_j a_j > 0$ is the [output of a producer](output-of-a-producer-in-standard-form.md) with technology $1$, parameters $a_j/a$, input constants $1$ and output constant $b\,a^{\theta/(\theta-1)}$. An aggregator with only one input of positive weight is a positive multiple of this input, so it is a producer with any elasticity that the definition allows. A factor that the consumer's outermost aggregator uses directly first passes through a producer with this factor as its only input.
- An aggregator of finitely many inputs with constant returns to scale, the elasticity of substitution $1$ and at least two inputs of positive weight is not a producer of this form, since $\theta_i \ne 1$. For positive inputs it is the Cobb–Douglas limit, as $\theta_i \to 1$, of producers of this form.

This is not part of the definition.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
