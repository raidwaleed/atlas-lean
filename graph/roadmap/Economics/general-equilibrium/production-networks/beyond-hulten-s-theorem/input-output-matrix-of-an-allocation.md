# Input-output matrix of prices and an allocation

Let $N$ and $F$ be nonnegative integers, and let the indices $0, \dots, N$ stand for producers and $N+1, \dots, N+F$ for factors, as in a [CES economy in standard form](nested-ces-economy-in-standard-form.md). For all indices $i, j$ from $0$ to $N+F$, let $p_i$ be a real number, the price of $i$, let $x_{ij}$ be a real number, the amount of $j$ used by $i$, and let $y_i$ be a real number, the output or supply of $i$. The *input-output matrix* $\Omega$ is the square matrix of size $N+F+1$ with entries

$$\Omega_{ij} = \begin{cases} \dfrac{p_j x_{ij}}{p_i y_i} & \text{if } p_i y_i \ne 0, \\ 0 & \text{if } p_i y_i = 0. \end{cases}$$

If $p_i y_i \ne 0$, then $\Omega_{ij}$ is the expenditure $p_j x_{ij}$ of $i$ on $j$, divided by the sales $p_i y_i$ of $i$.

See [Feasible allocation of a CES economy in standard form](feasible-allocation-in-standard-form.md) for the allocations of such an economy. See [Leontief inverse of prices and an allocation](leontief-inverse-of-an-allocation.md) for the matrix that equals $(I - \Omega)^{-1}$ when this inverse exists and is $0$ otherwise. See [Input-output covariance under a producer's row](input-output-covariance.md) for the covariance that a row of $\Omega$ defines.

## Remarks

The source's claims beyond the statement above. The source takes the prices and the allocation of the steady state of the economy. There a factor uses no inputs, so its row of $\Omega$ is zero. This is not part of the definition.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
