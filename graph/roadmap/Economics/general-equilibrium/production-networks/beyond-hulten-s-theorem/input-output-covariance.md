# Input-output covariance under a producer's row

Let $N$ and $F$ be nonnegative integers, and let $\Omega$ be the [input-output matrix](input-output-matrix-of-an-allocation.md) of real prices $p_i$ and an allocation with real numbers $x_{ij}$ and $y_i$, for indices $i, j$ from $0$ to $N+F$. Write $\Omega^{(k)}$ for the $k$th row of $\Omega$. For a producer $k$, that is, $0 \le k \le N$, and vectors $u, v \in \mathbb{R}^{N+F+1}$ indexed by producers and factors, the *input-output covariance* is

$$\operatorname{Cov}_{\Omega^{(k)}}(u, v) = \sum_{l=0}^{N+F} \Omega_{kl}\, u_l v_l - \Bigl(\sum_{l=0}^{N+F} \Omega_{kl} u_l\Bigr)\Bigl(\sum_{l=0}^{N+F} \Omega_{kl} v_l\Bigr).$$

See [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) for the meaning of the indices. See [Input-output variance under a producer's row](../input-output-variance.md) for the case $u = v$. See [Input-output covariance with markups](../productivity-and-misallocation/input-output-covariance-with-markups.md) for the covariance under a row of the cost-based input-output matrix.

## Remarks

The source's claims beyond the statement above.

- If the entries $\Omega_{k0}, \dots, \Omega_{k,N+F}$ are nonnegative and sum to $1$, then $\operatorname{Cov}_{\Omega^{(k)}}(u, v)$ is the covariance of $u$ and $v$ under the probability vector given by row $k$ of $\Omega$. The source takes the prices and the allocation of the steady state of the economy.
- At the steady state this condition holds for every producer $k$. Here the prices $p_j$ with $j \ge 1$, the outputs and the normalizing constants are positive, the inputs are nonnegative, $x_{k0} = 0$, and each producer $k \ge 1$ maximizes its profit at the given prices. The reason (derived here): for $k \ge 1$ returns to scale are constant, so the maximal profit is $0$ and the sales of $k$ equal its expenditure on inputs. For final demand, $k = 0$, the price is $p_0 = \frac{1}{y_0}\sum_{j \ge 1} p_j x_{0j}$, so its sales equal its expenditure too; this is positive, since $y_0 > 0$ needs a positive input.

This is not part of the definition.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
