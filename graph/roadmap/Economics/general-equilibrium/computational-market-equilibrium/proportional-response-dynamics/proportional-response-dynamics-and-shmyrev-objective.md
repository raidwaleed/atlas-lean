# Proportional response dynamics in a linear Fisher market

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$, goods $j = 1, \dots, m$ and utility rates $u_{ij} \ge 0$. A *bid matrix* is a real matrix $b = (b_{ij}) \in \mathbb{R}^{n \times m}$, and $p_j(b) = \sum_i b_{ij}$ is the [price](prices-of-a-bid-matrix.md) of good $j$ under $b$.

The *proportional response dynamics* from a bid matrix $b(0)$ are the sequence of bid matrices $b(0), b(1), b(2), \dots$ defined by

$$b_{ij}(t+1) = \frac{B_i\, u_{ij}\, x_{ij}(t)}{\sum_{j'} u_{ij'}\, x_{ij'}(t)}, \qquad x_{ij}(t) = \frac{b_{ij}(t)}{p_j(b(t))}, \qquad t = 0, 1, 2, \dots$$

The starting matrix $b(0)$ may be any real matrix. A quotient with denominator $0$ is read as $0$: if $p_j(b(t)) = 0$, then $x_{ij}(t) = 0$ for every $i$, and if $\sum_{j'} u_{ij'}\, x_{ij'}(t) = 0$, then $b_{ij}(t+1) = 0$ for every $j$.

See [Feasible bid matrices of a linear Fisher market](feasible-bid-matrices.md) for the nonnegative bid matrices whose row sums are the budgets, and [Shmyrev's objective](shmyrev-objective.md) for the function studied along these dynamics.

## Remarks

The source's claims beyond the statement above. Suppose that $u_{ij} > 0$ for all $i, j$, that each good is in unit supply and that $b(0)$ is a feasible bid matrix with all entries positive. At round $t$ the price of good $j$ is the money bid on it, $p_j(b(t))$, buyer $i$ receives the amount $x_{ij}(t)$ of good $j$, and her next bids split her budget in proportion to the utilities $u_{ij}\, x_{ij}(t)$ that she just received.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)).
