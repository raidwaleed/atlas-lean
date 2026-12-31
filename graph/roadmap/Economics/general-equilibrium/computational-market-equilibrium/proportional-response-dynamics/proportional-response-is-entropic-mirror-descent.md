# Proportional response and entropic mirror descent

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$ such that $\sum_i B_i = 1$, goods $j = 1, \dots, m$ and utility rates $u_{ij} > 0$ for all $i, j$. Let $S$ be its set of [feasible bid matrices](feasible-bid-matrices.md), let $\varphi$ be [Shmyrev's objective](shmyrev-objective.md), and let $D(a \,\|\, b)$ be the [Kullback–Leibler divergence](divergence-of-bid-matrices.md). Let $\ell_\varphi(a; b)$ be the [linearization](linearization-of-shmyrev-objective.md) of $\varphi$ at $b$, and let $p_j(b) = \sum_i b_{ij}$ be the [price](prices-of-a-bid-matrix.md) of good $j$. Let $b(t) \in S$ have all entries positive, and let $b(t+1)$ be the next matrix of the [proportional response dynamics](proportional-response-dynamics-and-shmyrev-objective.md).

**Theorem.**

1. The proportional response update $b(t+1)$ minimizes over $a \in S$ the function $\ell_\varphi(a; b(t)) + D(a \,\|\, b(t))$: it is the step of the generalized gradient method with the Kullback–Leibler divergence, the Bregman divergence on $S$ of the unnormalized negative entropy $\omega(b) = \sum_{i,j} (b_{ij} \log b_{ij} - b_{ij})$ (with $0 \log 0 = 0$), and step parameter $\gamma = 1$, applied to $\varphi$ on $S$.
2. For all $a, b \in S$ with $b$ positive, $\varphi(a) = \ell_\varphi(a; b) + D(p(a) \,\|\, p(b))$, where $D(p(a) \,\|\, p(b)) = \sum_j p_j(a) \log (p_j(a)/p_j(b))$ with $0 \log 0 = 0$.

For $a, b \in S$ with $b$ positive, the gradient of $\omega$ at $b$ is $(\log b_{ij})_{i,j}$, and its Bregman divergence is

$$\omega(a) - \omega(b) - \sum_{i,j} \log b_{ij}\, (a_{ij} - b_{ij}) = \sum_{i,j} a_{ij} \log \frac{a_{ij}}{b_{ij}} - \sum_{i,j} a_{ij} + \sum_{i,j} b_{ij} = D(a \,\|\, b),$$

since the entries of $a$ and those of $b$ both sum to $\sum_i B_i = 1$. The source gives this identity in Section 3.

For part 1, the function to minimize separates over buyers. After dividing buyer $i$'s bids by $B_i$, buyer $i$'s part is $B_i$ times an entropic prox step on the probability simplex with linear term $(\nabla\varphi(b(t)))_{i\cdot}$, since

$$D(a\|b) = \sum_i B_i\, \mathrm{KL}(a_{i\cdot}/B_i \,\|\, b_{i\cdot}/B_i)$$

on $S$. That step is solved by the multiplicative update

$$b_{ij}(t+1) \propto b_{ij}(t)\, e^{-(\nabla\varphi(b(t)))_{ij}} \propto b_{ij}(t)\, u_{ij}/p_j(b(t)),$$

which is the proportional response rule; the update satisfies the optimality condition of the step with equality, and a convex function lies above its tangent, so it is a minimizer. Part 2 is a direct computation using $\sum_{i,j} a_{ij} = \sum_{i,j} b_{ij} = 1$: the difference $\varphi(a) - \ell_\varphi(a; b)$ telescopes to $\sum_{i,j} a_{ij} \log(p_j(a)/p_j(b))$. The source writes the linearization in its update (12) with its arguments in the other order; this page follows its general update (7).

## Depends on

- [Linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md)
- [Feasible bid matrices of a linear Fisher market](feasible-bid-matrices.md)
- [Prices of a bid matrix](prices-of-a-bid-matrix.md)
- [Proportional response dynamics in a linear Fisher market](proportional-response-dynamics-and-shmyrev-objective.md)
- [Shmyrev's objective](shmyrev-objective.md)
- [Linearization of Shmyrev's objective](linearization-of-shmyrev-objective.md)
- [Kullback–Leibler divergence of bid matrices](divergence-of-bid-matrices.md)

## Proof depends on

- [Gradient of Shmyrev's objective at positive prices](gradient-of-shmyrev-objective.md)
- [The prox step of the entropy is the multiplicative-weights update](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/entropy-prox-multiplicative.md)
- [The Bregman divergence of the entropy is the Kullback–Leibler divergence](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-entropy-eq.md)
- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs, Lemma 11) and Lemma 13 with the bounds (13)–(15).
