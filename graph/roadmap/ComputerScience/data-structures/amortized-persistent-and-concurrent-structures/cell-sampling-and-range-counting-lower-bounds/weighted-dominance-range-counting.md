# Dynamic weighted orthogonal range counting

Let $[n]$ be a totally ordered set of $n$ coordinates. In the two-dimensional problem, each insertion adds a point of $[n]^2$ with an integer weight in $\{0,\ldots,2^{b(n)}-1\}$, where the bit length $b(n)$ is a natural number of order $\Theta(\lg n)$ as $n$ grows. A query $(x,y)\in[n]^2$ asks for the exact sum of the weights of the inserted points whose first coordinate is at most $x$ and whose second coordinate is at most $y$. Repeated insertions contribute separately, and an empty sum is zero.

The [cell-probe formulation with a cap on insertions](bounded-insertion-weighted-dominance.md) takes an arbitrary weight length and offers two correctness modes. Here the query specifies an exact answer without a cap on the number of insertions.

## Depends on

- [Amortized update and query cost of a dynamic cell-probe structure](../dynamic-information-transfer-lower-bounds/amortized-cell-probe-costs.md)

## Sources

- Kasper Green Larsen, "The Cell Probe Complexity of Dynamic Range Counting", STOC (2012), arXiv:1105.5933.
