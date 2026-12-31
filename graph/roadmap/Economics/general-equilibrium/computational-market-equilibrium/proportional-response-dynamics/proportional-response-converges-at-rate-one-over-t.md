# Shmyrev's objective along proportional response dynamics

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$ such that $\sum_i B_i = 1$, goods $j = 1, \dots, m$ and utility rates $u_{ij} > 0$ for all $i, j$. Let $S$ be its set of [feasible bid matrices](feasible-bid-matrices.md), let $\varphi$ be [Shmyrev's objective](shmyrev-objective.md), and let $D(a \,\|\, b)$ be the [Kullback–Leibler divergence](divergence-of-bid-matrices.md). Let $b(t)$ be the [proportional response dynamics](proportional-response-dynamics-and-shmyrev-objective.md) from a positive bid matrix $b(0) \in S$, and let $b^\star$ minimize $\varphi$ over the compact set $S$.

**Theorem.**

1. $\varphi(b(t+1)) \le \varphi(b(t))$ for every $t \ge 0$;
2. For every $N \ge 1$,

    $$\sum_{t=1}^{N} \bigl(\varphi(b(t)) - \varphi(b^\star)\bigr) \le D(b^\star \,\|\, b(0)),$$

    and hence $\varphi(b(N)) - \varphi(b^\star) \le D(b^\star \,\|\, b(0))/N$;

3. if $b_{ij}(0) = B_i/m$ for all $i, j$, then $D(b^\star \,\|\, b(0)) \le \log(mn)$, so $\varphi(b(N)) - \varphi(b^\star) \le \log(mn)/N$ for $N \ge 1$.

**Proof.** Repeat the proof of the rate of the Bregman gradient method with $X = S$ and $f = \varphi$. Its derivative evaluations are at $b(t)$ and $b(t+1)$, so convexity on $S$, differentiability at the iterates, the relative-smoothness inequality, and the step minimization suffice. Since the budgets sum to one, $S$ is a nonempty compact convex subset of the probability simplex in $\mathbb{R}^{n \times m}$; its affine hull is $\{b : \sum_j b_{ij} = B_i \text{ for all } i\}$, and its relative interior $X^o$ consists of the positive bid matrices in $S$. Every iterate is a positive matrix in $S$: if $b(t)$ is positive, then $p_j(b(t)) = \sum_i b_{ij}(t) > 0$ and $x_{ij}(t) = b_{ij}(t)/p_j(b(t)) > 0$, so each $b_{ij}(t+1)$ is positive because every $u_{ij} > 0$, and $\sum_j b_{ij}(t+1) = B_i$; induct from $b(0)$. The function $\varphi$, defined on all of $\mathbb{R}^{n \times m}$, is [convex on $S$](convexity-of-shmyrev-objective.md) and [differentiable](gradient-of-shmyrev-objective.md) at every positive $b \in S$, where all prices $p_j(b) = \sum_i b_{ij}$ are positive. Take $\omega(b) = \sum_{i,j} b_{ij} \log b_{ij}$ with $0 \log 0 = 0$, extended to all of $\mathbb{R}^{n \times m}$ by giving entries $\le 0$ the value $0$; it is convex on $S$ and differentiable at the positive matrices, and, since the entries of a matrix in $S$ sum to one, its [Bregman divergence](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-entropy-eq.md) $V_b(a)$, for $a \in S$ and positive $b \in S$, is $D(a \,\|\, b)$. The relative smoothness condition with $\gamma = 1$, $\varphi(a) \le \ell_\varphi(a; b) + D(a \,\|\, b)$ for $a \in S$ and positive $b \in S$, with the [linearization](linearization-of-shmyrev-objective.md) $\ell_\varphi$, follows from the identity $\varphi(a) = \ell_\varphi(a; b) + D(p(a) \,\|\, p(b))$ of [proportional response and entropic mirror descent](proportional-response-is-entropic-mirror-descent.md) and the log-sum inequality applied, for each good $j$, to the bids $(a_{ij})_i$ and $(b_{ij})_i$, which gives $p_j(a) \log (p_j(a)/p_j(b)) \le \sum_i a_{ij} \log (a_{ij}/b_{ij})$. By the same page each step of the dynamics is the step of the Bregman gradient method for $\varphi$ on $S$ with $\gamma = 1$, and, as shown above, every iterate $b(t)$ is positive, so all iterates lie in $X^o$. The minimizer $b^\star$ exists because $\varphi$ is continuous on the compact set $S$; it may lie on the boundary of $S$, which that argument allows, and $D(b^\star \,\|\, b(0))$ is computed with $0 \log 0 = 0$. Parts 1 and 2 are then the rate of the Bregman gradient method under relative smoothness. For part 3,

$$D(b^\star \,\|\, b(0)) = \log m + \sum_{i,j} b^\star_{ij} \log b^\star_{ij} - \sum_i B_i \log B_i \le \log m + \log n,$$

because $\sum_{i,j} b^\star_{ij} \log b^\star_{ij} \le 0$ and $-\sum_i B_i \log B_i \le \log n$ for budgets summing to one.

## Depends on

- [Linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md)
- [Feasible bid matrices of a linear Fisher market](feasible-bid-matrices.md)
- [Proportional response dynamics in a linear Fisher market](proportional-response-dynamics-and-shmyrev-objective.md)
- [Shmyrev's objective](shmyrev-objective.md)
- [Kullback–Leibler divergence of bid matrices](divergence-of-bid-matrices.md)

## Proof depends on

- [Prices of a bid matrix](prices-of-a-bid-matrix.md)
- [Linearization of Shmyrev's objective](linearization-of-shmyrev-objective.md)
- [Convexity of Shmyrev's objective on the feasible bid matrices](convexity-of-shmyrev-objective.md)
- [Gradient of Shmyrev's objective at positive prices](gradient-of-shmyrev-objective.md)
- [Proportional response and entropic mirror descent](proportional-response-is-entropic-mirror-descent.md)
- [Rate of the Bregman gradient method under relative smoothness](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-gradient-method-relative-smoothness-rate.md)
- [Log-sum inequality](../../../../InformationTheory/information-inequalities/sum-mul-log-sum-div-sum-le-sum-mul-log-d.md)
- [The Bregman divergence of the entropy is the Kullback–Leibler divergence](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-entropy-eq.md)
- [Three-point identity for Bregman divergences](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-three-point.md)
- [Optimality criterion for convex problems](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs, Lemma 11) and Lemma 13 with the bounds (13)–(15).
