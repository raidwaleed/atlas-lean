# Input-output variance under a producer's row

Let $N$ and $F$ be nonnegative integers, and let $\Omega$ be the [input-output matrix](beyond-hulten-s-theorem/input-output-matrix-of-an-allocation.md) of real prices $p_i$ and an allocation with real numbers $x_{ij}$ and $y_i$, for indices $i, j$ from $0$ to $N+F$. Write $\Omega^{(k)}$ for the $k$th row of $\Omega$. For a producer $k$, that is, $0 \le k \le N$, and a vector $u \in \mathbb{R}^{N+F+1}$ indexed by producers and factors, the *input-output variance* is

$$\operatorname{Var}_{\Omega^{(k)}}(u) = \operatorname{Cov}_{\Omega^{(k)}}(u, u),$$

where $\operatorname{Cov}_{\Omega^{(k)}}$ is the [input-output covariance](beyond-hulten-s-theorem/input-output-covariance.md) under row $k$. Written out, this is

$$\operatorname{Var}_{\Omega^{(k)}}(u) = \sum_{l=0}^{N+F} \Omega_{kl}\, u_l^2 - \Bigl(\sum_{l=0}^{N+F} \Omega_{kl} u_l\Bigr)^2.$$

If $p_k y_k = 0$, then row $k$ of $\Omega$ is $0$ by convention, so the variance is $0$.

See [Nested-CES economy in standard form](beyond-hulten-s-theorem/nested-ces-economy-in-standard-form.md) for the meaning of the indices.

## Remarks

The source's claims beyond the statement above.

- If the entries $\Omega_{k0}, \dots, \Omega_{k,N+F}$ are nonnegative and sum to $1$, then $\operatorname{Var}_{\Omega^{(k)}}(u)$ is the variance of $u$ under the probability vector given by row $k$ of $\Omega$.
- The source takes the prices and the allocation of the steady state of the economy.

This is not part of the definition.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
