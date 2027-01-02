# Regeneration formula for the stationary mean of a reset trace

Fix a policy $\mu$ in the setting of the page on the [gradient of the average cost](average-cost-policy-gradient.md), so that the state chain is a finite irreducible Markov chain, and let $Y_k=(X_k,U_k)$, $k\in\mathbb Z$, be the stationary chain of states and actions. Fix a state $x^\ast$, and let $T_k$ be the last time $l\le k$ with $X_l=x^\ast$ and $\sigma=\inf\{i\ge1:X_i=x^\ast\}$. Let $a$ be an $\mathbb R^m$-valued function on $\mathcal X\times\mathcal U$ and $b$ a real function on $(\mathcal X\times\mathcal U)^2$, and put $Z_k=\sum_{l=T_k}^ka(Y_l)$.

Then $T_k$ is finite almost surely, $\mathbb E\,\sigma<\infty$, and for every $k\in\mathbb Z$

$$
\mathbb E\bigl[b(Y_k,Y_{k+1})Z_k\bigr]=\mathbb E\Bigl[a(Y_0)\sum_{j=0}^{\sigma-1}b(Y_j,Y_{j+1})\Bigr].
$$

## Depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md), for the setting

## Proof depends on

- [Geometric tail and finite mean of the absorption time](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/geometric-tail-of-the-absorption-time.md): with $A=\{x^\ast\}$, irreducibility gives $\mathbb P_x(T>nN)\le(1-\delta)^n$ uniformly in $x$; as $\sigma$ is one step followed by such an entry time, $\sigma$ has a geometric tail and finite mean under every start, hence under the stationary law. By stationarity the probability of no visit to $x^\ast$ in $[k-n,k]$ equals that in $[0,n]$, which tends to $0$, so $T_k>-\infty$ almost surely.
- Decomposition and shift: as $T_k$ is finite, $Z_k=\sum_{j\ge0}a(Y_{k-j})\mathbf 1[X_i\ne x^\ast\text{ for }k-j<i\le k]$ with finitely many nonzero terms. The $j$-th product $a(Y_{k-j})\,b(Y_k,Y_{k+1})\,\mathbf 1[X_i\ne x^\ast\text{ for }k-j<i\le k]$ is a fixed function of the block $(Y_{k-j},\ldots,Y_{k+1})$, and the same function of $(Y_0,\ldots,Y_{j+1})$ is $a(Y_0)\,b(Y_j,Y_{j+1})\,\mathbf 1[\sigma>j]$; by stationarity the two blocks have the same law, so the two products have the same expectation. Only expectations are identified, not the indicators pathwise (plain text).
- [Tail-sum formula for a random time](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md): $\sum_{j\ge0}\Pr(\sigma>j)=\mathbb E\,\sigma<\infty$. The expected norms of the $j$-th terms on either side are at most $\max|a|\max|b|\Pr(\sigma>j)$, by the same stationarity for the left side, so they are summable.
- [Integrating a countable sum of nonnegative functions](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md) and the integral of a series with summable expected norms (Mathlib, `MeasureTheory.integral_tsum`): the summable expected norms make both series integrable, and the expectation of each series is the series of the expectations, which agree term by term.

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
