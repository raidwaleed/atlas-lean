# Convexity of Shmyrev's objective on the feasible bid matrices

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$, goods $j = 1, \dots, m$ and utility rates $u_{ij} \ge 0$. Let $S \subseteq \mathbb{R}^{n \times m}$ be its set of [feasible bid matrices](feasible-bid-matrices.md), and let $\varphi$ be [Shmyrev's objective](shmyrev-objective.md).

**Theorem.** The function $\varphi$ is convex on $S$.

**Proof.** The set $S$ is convex. On $S$, the term $-\sum_{i,j} b_{ij} \log u_{ij}$ is linear in $b$, and each price $p_j(b) = \sum_i b_{ij}$ is linear in $b$ with $p_j(b) \ge 0$. The function $t \mapsto t \log t$, with $0 \log 0 = 0$, is convex on $[0, \infty)$. A convex function of a linear map is convex, and a sum of convex functions is convex.

## Depends on

- [Linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md)
- [Feasible bid matrices of a linear Fisher market](feasible-bid-matrices.md)
- [Shmyrev's objective](shmyrev-objective.md)

## Proof depends on

- [Prices of a bid matrix](prices-of-a-bid-matrix.md)
- [The function $t \mapsto -t \log t$ is concave on the nonnegative reals](../../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/concavity-of-neg-mul-log.md)

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Section 2.1 (convexity of program (2)).
