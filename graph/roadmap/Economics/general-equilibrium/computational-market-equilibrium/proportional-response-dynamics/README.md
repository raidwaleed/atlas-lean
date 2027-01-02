# Proportional response dynamics

In a linear Fisher market with positive utility rates and budgets summing to one, let $S$ be the set of feasible bid matrices, let $\varphi$ be Shmyrev's objective, which is convex on $S$, and let $b^\star$ minimize $\varphi$ over $S$. In the proportional response dynamics, prices are the sums of the bids and each buyer splits her budget in proportion to the utility each good gave her in the last round. Started from a matrix $b(0) \in S$ with all entries positive, they never increase $\varphi$, and $\varphi(b(t)) - \varphi(b^\star) \le D(b^\star \| b(0))/t$ for every $t \ge 1$, which is at most $\log(mn)/t$ from the uniform initial bids $b_{ij}(0) = B_i/m$ of $n$ buyers with budgets $B_i$ on $m$ goods; each round is one step of mirror descent with the Kullback–Leibler divergence.

## Idea

The dynamics are simple and distributed: a good only needs its bids and a buyer only needs the prices of the goods she bids on, and there is no step size. Birnbaum, Devanur and Xiao explain their speed by recognizing each round as a step of mirror descent on Shmyrev's convex objective, whose relation to market equilibria is the subject of Shmyrev's paper and is not stated here. The objective is not smooth in the Euclidean sense, but its gap to its linearization is a Kullback–Leibler divergence between price vectors, which the log-sum inequality bounds by the divergence between bid matrices; this relative smoothness gives the rate in the card's main statement.

## Statements

- [Shmyrev's objective along proportional response dynamics](proportional-response-converges-at-rate-one-over-t.md)
- [Proportional response and entropic mirror descent](proportional-response-is-entropic-mirror-descent.md)
- [Proportional response dynamics in a linear Fisher market](proportional-response-dynamics-and-shmyrev-objective.md)
- [Feasible bid matrices of a linear Fisher market](feasible-bid-matrices.md)
- [Prices of a bid matrix](prices-of-a-bid-matrix.md)
- [Shmyrev's objective](shmyrev-objective.md)
- [Kullback–Leibler divergence of bid matrices](divergence-of-bid-matrices.md)
- [Linearization of Shmyrev's objective](linearization-of-shmyrev-objective.md)
- [Convexity of Shmyrev's objective on the feasible bid matrices](convexity-of-shmyrev-objective.md)
- [Gradient of Shmyrev's objective at positive prices](gradient-of-shmyrev-objective.md)

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs, Lemma 11) and Lemma 13 with the bounds (13)–(15).
- V. I. Shmyrev, "An algorithm for finding equilibrium in the linear exchange model with fixed budgets", *Journal of Applied and Industrial Mathematics*, 2009, <https://doi.org/10.1134/S1990478909040097>, for the convex program.
