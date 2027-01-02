# Von Thünen rings for linear bid rents

Land lies around a market, and $x \ge 0$ is the distance of a piece of land from the market. There are $m \ge 1$ uses of land. Use $i$ can pay the bid rent

$$\psi_i(x) = \alpha_i - \beta_i x$$

for one unit of land at distance $x$, with constants $\alpha_i \in \mathbb{R}$ and $\beta_i > 0$. For a crop with the yield $y > 0$ per unit of land, the price $q$ at the market, the production cost $c$ and the transport cost $t > 0$ per unit of distance, all three for one unit of the crop, this holds with $\alpha = y(q - c)$ and $\beta = y t$. Suppose that the slopes are distinct and number the uses so that $\beta_1 > \beta_2 > \dots > \beta_m$. Land that is not used pays nothing; count this as use $m + 1$, with $\alpha_{m+1} = \beta_{m+1} = 0$.

Land goes to the highest bidder: let $Z_j$ be the set of all $x \ge 0$ with $\psi_j(x) = \max_{1 \le k \le m+1} \psi_k(x)$, for $j = 1, \dots, m + 1$. Then the sets $Z_j$ cover $[0, \infty)$, and

$$Z_j = \{x \ge 0 : \ell_j \le x \le r_j\}, \qquad \ell_j = \max_{i < j} \frac{\alpha_i - \alpha_j}{\beta_i - \beta_j}, \qquad r_j = \min_{k > j} \frac{\alpha_j - \alpha_k}{\beta_j - \beta_k},$$

where the maximum over the empty set is $-\infty$ and the minimum over the empty set is $+\infty$. So each $Z_j$ is an interval, which can be empty or a single point.

The uses are ordered by the slopes of their bid rents: if $i < j$, $x \in Z_i$ and $x' \in Z_j$, then $x \le x'$. In particular, two different sets $Z_i$ and $Z_j$ have at most one common point.

## Expansion

For $i < j$ the affine function $\psi_i - \psi_j$, extended to all real $x$, is strictly decreasing with the zero $(\alpha_i - \alpha_j)/(\beta_i - \beta_j)$, which can be negative. So, for $x \ge 0$, use $j$ bids at least as much as use $i$ exactly if $x$ is at least this number, and use $i$ bids at least as much as use $j$ exactly if $x$ is at most this number. Collecting these conditions for all other uses gives the interval, and the same number separates $Z_i$ from $Z_j$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fujita's book for the allocation of land to the use with the highest bid rent and for the order of the uses by the steepness of their bid rent curves, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. H. von Thünen, *Der isolierte Staat in Beziehung auf Landwirtschaft und Nationalökonomie*, Perthes, Hamburg, 1826 (not read; unverified).
- M. Fujita, *Urban Economic Theory: Land Use and City Size*, Cambridge University Press, 1989, [doi:10.1017/cbo9780511625862](https://doi.org/10.1017/cbo9780511625862) (not read; unverified).
