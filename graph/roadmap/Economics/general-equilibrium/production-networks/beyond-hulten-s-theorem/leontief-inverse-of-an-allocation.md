# Leontief inverse of prices and an allocation

Let $N$ and $F$ be nonnegative integers, and let $\Omega$ be the [input-output matrix](input-output-matrix-of-an-allocation.md) of real prices $p_i$ and an allocation with real numbers $x_{ij}$ and $y_i$, for indices $i, j$ from $0$ to $N+F$. The *Leontief inverse* is the matrix

$$\Psi = \begin{cases} (I - \Omega)^{-1} & \text{if } I - \Omega \text{ is invertible}, \\ 0 & \text{otherwise}, \end{cases}$$

where $I$ is the identity matrix of size $N+F+1$. We write $\Psi_{(i)}$ for the $i$th column of $\Psi$.

See [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) for the meaning of the indices.

## Remarks

The source's claims beyond the statement above. The source takes the prices and the allocation of the steady state of the economy. This is not part of the definition.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
