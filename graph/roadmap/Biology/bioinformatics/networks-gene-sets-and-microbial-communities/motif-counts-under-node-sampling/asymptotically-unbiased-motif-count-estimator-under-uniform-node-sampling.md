# Motif-count estimator under uniform node sampling

**Model.** Let $G$ be a (directed or undirected) network on $n$ known nodes with adjacency matrix $A$, and let $\mathcal M$ be a motif on $m \ge 1$ nodes. Write the number of occurrences of $\mathcal M$ in $G$ as

$$N = \sum_{1\le i_1<\cdots<i_m\le n} f\big(A[\{i_1,\dots,i_m\}]\big),$$

where $f$ counts the occurrences of $\mathcal M$ on the induced submatrix. Each node is included independently with probability $p \in (0,1)$, $X_i \sim \mathrm{Bernoulli}(p)$, and the observed network $G_{\mathrm{obs}}$ is the subgraph induced on the $n_{\mathrm{obs}} = \sum_i X_i$ sampled nodes, in which the motif count $\tilde N = \sum f(A[\{i_1,\dots,i_m\}])\,X_{i_1}\cdots X_{i_m}$ is observed exactly. The estimator scales by the ratio of the numbers of $m$-node subsets:

$$\hat N = \frac{\binom{n}{m}}{\binom{n_{\mathrm{obs}}}{m}}\,\tilde N \qquad (\hat N = 0 \text{ if } n_{\mathrm{obs}} < m).$$

**Theorem.**

1. For every motif,

    $$\mathbb E[\hat N] = N\cdot P\big(n_{\mathrm{obs}} \ge m\big) = N\Big(1 - \sum_{r=0}^{m-1}\binom{n}{r}p^r(1-p)^{n-r}\Big),$$

    so, for fixed $p$ and $m$ and networks with $N > 0$, $\hat N$ is asymptotically unbiased, $\mathbb E[\hat N]/N \to 1$ as $n \to \infty$, and the convergence is exponentially fast in $n$.

2. If $G$ is a simple undirected graph, then for the link count ($m = 2$) the variance of $\hat N$ is a combination of the numbers of links and three-node paths (pairs of links that share a node) of $G$ and of the square of the number of links, with coefficients that depend on $n$ and $p$. For fixed $p$, if the number $N$ of links tends to infinity and the number of three-node paths divided by $N^2$ tends to $0$, then $\operatorname{Var}(\hat N/N) \to 0$ as $n \to \infty$, so $\hat N/N$ tends to $1$ in probability. The source treats graphs from the Erdős–Rényi, preferential-attachment, duplication and geometric models. (Item 1 holds for directed networks as well; item 2 is for simple undirected networks only.)

**Remarks.** For random graphs let the nodes be sampled independently of the graph, with fixed $p$, and put $\hat N/N = 0$ when $N = 0$; read the condition of item 2 in the same way, with $0$ for the ratio to $N^2$ when $N = 0$. In each of the following models this condition holds in probability, $\hat N/N$ tends to $1$ in probability, and the variance of $\hat N/N$, over the graph and the sample, tends to $0$.

- The Erdős–Rényi model with link probability $q_n$, if $n^2 q_n \to \infty$.
- The geometric model, where $n$ independent uniform points on a flat torus, or in a fixed measurable set $D\subseteq\mathbb R^d$ of positive finite volume, are joined if their distance is at most $r_n$, if $n^2 q_n \to \infty$ for the probability $q_n$ of a link.
- Preferential attachment, where the graph starts from a fixed finite simple graph with at least $k$ nodes of positive degree, and each new node is joined to $k$ different old nodes, drawn one after the other with probability proportional to their degrees, for a fixed $k\ge1$.
- Full duplication, where the graph starts from a fixed finite simple graph with at least one link and each new node is joined to all neighbours of an old node chosen uniformly.

For a motif on zero nodes, the original and sampled counts both equal $f(A[\varnothing])$, and the scaling factor is $\binom n0/\binom{n_{\mathrm{obs}}}0=1$. Thus $\hat N=N$ for every sample, and the expectation formula in item 1 extends to $m=0$.

## Depends on

- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Expansion

If $m > n$, there are no $m$-subsets and $N = \hat N = 0$. For $m \le n$, by linearity it suffices to treat one $m$-subset. Conditioning on its $m$ nodes being sampled (probability $p^m$), $n_{\mathrm{obs}} = m + Z$ with $Z \sim \mathrm{Binomial}(n-m,p)$, so

$$\mathbb E[\hat N] = N\binom{n}{m}p^m\,\mathbb E\Big[\binom{m+Z}{m}^{-1}\Big] = N\sum_{z=0}^{n-m}\binom{n}{m+z}p^{m+z}(1-p)^{n-m-z},$$

using $\binom{n}{m}\binom{n-m}{z} = \binom{n}{m+z}\binom{m+z}{m}$; the last sum is $P(\mathrm{Binomial}(n,p) \ge m)$. The notions of unbiasedness and consistency here refer to the network size growing, not to repeated samples from a fixed network. Applied to the human interactome, the estimator projects the totals of 14 small motifs from the currently mapped fraction of proteins.

## Sources

- N. H. Tran, K. P. Choi, L. Zhang, "Counting motifs in the human interactome", Nature Communications 4:2241 (2013), Methods, estimator (1), Eqs (2)–(5), Theorems 1–2 and Table 1, <https://doi.org/10.1038/ncomms3241>, PMCID PMC3741638.
