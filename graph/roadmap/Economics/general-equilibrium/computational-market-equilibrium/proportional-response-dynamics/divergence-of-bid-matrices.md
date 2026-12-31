# Kullback–Leibler divergence of bid matrices

For bid matrices $a, b \in \mathbb{R}^{n \times m}$ of $n$ buyers and $m$ goods with $a_{ij} \ge 0$ and $b_{ij} > 0$ for all $i, j$, the *Kullback–Leibler divergence* of $a$ from $b$ is

$$D(a \,\|\, b) = \sum_{i,j} a_{ij} \log \frac{a_{ij}}{b_{ij}},$$

with $0 \log 0 = 0$. The same formula defines $D(a \,\|\, b)$ for all real matrices $a, b \in \mathbb{R}^{n \times m}$, with these conventions: a term with $a_{ij} = 0$ or $b_{ij} = 0$ is $0$, and $\log z$ is read as $\log |z|$ for $z < 0$. In particular a term with $a_{ij} > 0$ and $b_{ij} = 0$ counts as $0$, not as $+\infty$.

See [Feasible bid matrices of a linear Fisher market](feasible-bid-matrices.md) for a set of nonnegative matrices with given row sums, and [The Bregman divergence of the entropy is the Kullback–Leibler divergence](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-entropy-eq.md) for its relation to Bregman divergences.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Section 2 (the generalized gradient method (7), condition (8)) and Section 3.
