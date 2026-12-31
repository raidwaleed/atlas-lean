# Prices of a bid matrix

Let $b = (b_{ij}) \in \mathbb{R}^{n \times m}$ be a bid matrix for $n$ buyers and $m$ goods: a real matrix whose entry $b_{ij}$ is the bid of buyer $i$ on good $j$. The *price* of good $j$ under $b$ is

$$p_j(b) = \sum_{i=1}^{n} b_{ij},$$

the sum of the bids on it. The entries of $b$ may be any real numbers.

See [Feasible bid matrices of a linear Fisher market](feasible-bid-matrices.md) for the bid matrices with nonnegative entries and prescribed row sums.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)) and Section 2 (program (2)).
