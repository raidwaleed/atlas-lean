# Shmyrev's objective

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$, goods $j = 1, \dots, m$ and utility rates $u_{ij} \ge 0$. For a bid matrix $b \in \mathbb{R}^{n \times m}$ let $p_j(b) = \sum_i b_{ij}$ be the [price](prices-of-a-bid-matrix.md) of good $j$ under $b$. *Shmyrev's objective* is the function $\varphi \colon \mathbb{R}^{n \times m} \to \mathbb{R}$ given by

$$\varphi(b) = -\sum_{i,j} b_{ij} \log u_{ij} + \sum_j g(p_j(b)), \qquad g(t) = \begin{cases} t \log t & \text{if } t > 0, \\ 0 & \text{if } t \le 0. \end{cases}$$

Here $\log$ is the natural logarithm, and $\log 0$ is read as $0$, so that the terms of the first sum with $u_{ij} = 0$ are $0$.

See [Convexity of Shmyrev's objective on the feasible bid matrices](convexity-of-shmyrev-objective.md) and [Gradient of Shmyrev's objective at positive prices](gradient-of-shmyrev-objective.md) for two theorems on $\varphi$, and [Linearization of Shmyrev's objective](linearization-of-shmyrev-objective.md) for the notation $\ell_\varphi(a; b)$.

## Remarks

The source's claims beyond the statement above. Suppose that $u_{ij} > 0$ for all $i, j$. On the set $S$ of [feasible bid matrices](feasible-bid-matrices.md),

$$\varphi(b) = -\sum_{i,j} b_{ij} \log u_{ij} + \sum_j p_j(b) \log p_j(b)$$

with $0 \log 0 = 0$, and $\varphi$ is the negative of the objective of Shmyrev's convex program, which is maximized over $S$.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Section 2 (program (2)).
