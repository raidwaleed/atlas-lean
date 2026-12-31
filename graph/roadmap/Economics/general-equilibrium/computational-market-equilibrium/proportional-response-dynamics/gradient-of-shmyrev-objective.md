# Gradient of Shmyrev's objective at positive prices

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$, goods $j = 1, \dots, m$ and utility rates $u_{ij} > 0$ for all $i, j$. Let $\varphi \colon \mathbb{R}^{n \times m} \to \mathbb{R}$ be [Shmyrev's objective](shmyrev-objective.md), and let $b \in \mathbb{R}^{n \times m}$ be a bid matrix whose [prices](prices-of-a-bid-matrix.md) $p_j(b) = \sum_i b_{ij}$ are positive for every $j$.

**Theorem.** The function $\varphi$ is differentiable at $b$, and for all $i, j$

$$\frac{\partial \varphi}{\partial b_{ij}}(b) = -\log u_{ij} + \log p_j(b) + 1 = 1 - \log \frac{u_{ij}}{p_j(b)}.$$

**Proof.** Each $p_j$ is continuous, so all prices are positive on a neighborhood of $b$ in $\mathbb{R}^{n \times m}$. At every $c$ in this neighborhood

$$\varphi(c) = -\sum_{i,j} c_{ij} \log u_{ij} + \sum_j p_j(c) \log p_j(c),$$

and the derivative of $t \log t$ at $t > 0$ is $\log t + 1$. The chain rule gives the formula.

## Depends on

- [Linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md)
- [Prices of a bid matrix](prices-of-a-bid-matrix.md)
- [Shmyrev's objective](shmyrev-objective.md)

## Proof depends on

None.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Section 4 (the gradient).
