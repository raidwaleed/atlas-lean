# Obligations, claims and net positions under compression

Consider a liabilities matrix $X$ of finitely many nodes, with nonnegative entries and zero diagonal, a conservative compression network cycle $\mathcal{C}$ of $X$ with node set $\mathcal{C}_{\text{nodes}}$, edge set $\mathcal{C}_{\text{edges}}$ and maximal capacity $\mu_{\max} > 0$, and the $\mu$-compressed liabilities matrix $X^{\mathcal{C}, \mu}$ for $0 < \mu \le \mu_{\max}$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): $X^{\mathcal{C}, \mu}_{ij} = X_{ij} - \mu$ for $(i, j) \in \mathcal{C}_{\text{edges}}$, and $X^{\mathcal{C}, \mu}_{ij} = X_{ij}$ otherwise. The *total obligations* of node $i$ are $\sum_j X_{ij}$, its *total claims* are $\sum_j X_{ji}$, and its *net position* is $\sum_j (X_{ji} - X_{ij})$.

**Theorem.**

1. For every node $i \in \mathcal{C}_{\text{nodes}}$,

    $$\sum_j X^{\mathcal{C}, \mu}_{ij} = \sum_j X_{ij} - \mu \qquad\text{and}\qquad \sum_j X^{\mathcal{C}, \mu}_{ji} = \sum_j X_{ji} - \mu.$$

2. For every node $i \notin \mathcal{C}_{\text{nodes}}$,

    $$\sum_j X^{\mathcal{C}, \mu}_{ij} = \sum_j X_{ij} \qquad\text{and}\qquad \sum_j X^{\mathcal{C}, \mu}_{ji} = \sum_j X_{ji}.$$

3. For every node $i$,

    $$\sum_j \bigl(X^{\mathcal{C}, \mu}_{ji} - X^{\mathcal{C}, \mu}_{ij}\bigr) = \sum_j (X_{ji} - X_{ij}).$$

In particular, by parts 1 and 2, the gross position $\sum_j X_{ji} + \sum_j X_{ij}$ of a node falls by exactly $2\mu$ if the node is in $\mathcal{C}_{\text{nodes}}$, and is unchanged otherwise.

## Remarks

The source's claims beyond the statement above.

- $X^{\mathcal{C}, \mu}$ is a liabilities matrix: $X^{\mathcal{C}, \mu}_{ij} \ge 0$ for all $i, j$ and $X^{\mathcal{C}, \mu}_{ii} = 0$ for all $i$.
- $X^{\mathcal{C}, \mu}_{ij} \le X_{ij}$ for all $i, j$.

## Proof sketch

Compression subtracts $\mu$ from $X_{ij}$ exactly for the edges $(i, j) \in \mathcal{C}_{\text{edges}}$ and leaves all other entries unchanged.

A node $i \in \mathcal{C}_{\text{nodes}}$ is the tail of exactly one cycle edge $(i, \operatorname{suc}(i))$ and the head of exactly one cycle edge $(\operatorname{pred}(i), i)$, since the cycle visits each of its vertices once. Hence its row sum and its column sum each decrease by $\mu$. A node not on the cycle is the tail or head of no cycle edge. Part 3 is the difference of the two equations in part 1 or in part 2.

For the first remark, $X_{ij} - \mu \ge \mu_{\max} - \mu \ge 0$ for an edge $(i, j) \in \mathcal{C}_{\text{edges}}$, since $\mu_{\max}$ is the minimum of $X$ over the cycle's edges. The cycle contains no edge $(i, i)$, since its edges have positive entries and $X_{ii} = 0$.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Appendix B, Lemma B.1 (its part 4 is the conservation of net positions) and its proof; Definition 2.1.
