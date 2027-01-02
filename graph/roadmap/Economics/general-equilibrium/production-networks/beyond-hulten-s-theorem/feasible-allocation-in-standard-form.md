# Feasible allocation of a CES economy in standard form

In a [CES economy in standard form](nested-ces-economy-in-standard-form.md) with producers $0, \dots, N$ and factors $N+1, \dots, N+F$, let $A_i \in \mathbb{R}$ be the technology of each producer $i$. An *allocation* consists of real numbers $x_{ij}$, the amount of $j$ used by $i$, and $y_i$, the output or supply of $i$, for all indices $i, j$ from $0$ to $N+F$. It is called *feasible* when the following three conditions hold.

- *Factors are endowments:* $y_f = \bar y_f$ for every factor $f$, where $\bar y_f$ is the normalizing constant of $f$.
- *Production:* for every producer $i$, $y_i$ is the [output of $i$](output-of-a-producer-in-standard-form.md) from the inputs $x_{i1}, \dots, x_{i,N+F}$ with technology $A_i$.
- *Markets clear:* for every good and factor $i \ge 1$,

    $$y_i = \sum_{j=0}^{N} x_{ji}.$$

The numbers $x_{ij}$ and $y_i$ may be zero or negative. The numbers $x_{i0}$ for all $i$, and $x_{fj}$ for a factor $f$, do not enter the conditions.

See [Input-output matrix of prices and an allocation](input-output-matrix-of-an-allocation.md) for the expenditure shares of an allocation.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
