# Feasible bid matrices of a linear Fisher market

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$, goods $j = 1, \dots, m$ and utility rates $u_{ij} \ge 0$. A bid matrix is a real matrix $b = (b_{ij}) \in \mathbb{R}^{n \times m}$. The set of *feasible bid matrices* is

$$S = \Bigl\{ b \in \mathbb{R}^{n \times m} : b_{ij} \ge 0 \text{ for all } i, j, \ \sum_{j} b_{ij} = B_i \text{ for all } i \Bigr\}.$$

See [Prices of a bid matrix](prices-of-a-bid-matrix.md) for the column sums of $b$, and [Proportional response dynamics in a linear Fisher market](proportional-response-dynamics-and-shmyrev-objective.md) for a sequence of bid matrices.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)) and Section 2 (program (2)).
