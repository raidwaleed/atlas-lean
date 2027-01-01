# Weakly reversible deficiency-zero realizations with a common graph

Let $N$ be a [reaction network](../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md) with $n$ species and finitely many reactions between complexes in $\mathbb{R}^n$, and suppose that $N$ is [$\mathrm{WR}_0$-realizable](wr0-realizable-reaction-network.md): for every choice of positive rate constants it has a realization by a [weakly reversible deficiency-zero E-graph](weakly-reversible-deficiency-zero-e-graph.md) with positive rate constants. Then there is a weakly reversible deficiency-zero E-graph $G$ in $\mathbb{R}^n$ such that $N$ is [realizable by](realizability-of-a-reaction-network-by-another.md) $G$. Moreover, every weakly reversible deficiency-zero E-graph $G'$ in $\mathbb{R}^n$ such that $N$ is realizable by $G'$ has the same edges as $G$: for all $y, y' \in \mathbb{R}^n$, $G'$ has an edge from $y$ to $y'$ if and only if $G$ has one.

See [Positive equilibria of a network realized by a weakly reversible deficiency-zero network](equilibria-under-a-wr0-realization.md) for a consequence.

## Remarks

The construction of $G$ yields an algorithm that tests whether a network is $\mathrm{WR}_0$-realizable and finds $G$. In exact arithmetic the algorithm looks for a realization by a weakly reversible deficiency-zero E-graph with strictly positive rate constants on every edge, for the rate constants $1$ of $N$; if there is one, it tests, for each source, that the [reaction cone](reaction-cones-of-a-realizing-network.md) of $N$ lies in the cone of this graph. The network is $\mathrm{WR}_0$-realizable exactly if both steps succeed, and then the graph is $G$. This is derived here and is not part of the formal statement.

The graphs $G$ and $G'$ can differ in vertices without edges. This is not part of the formal statement.

## Proof sketch

Let $G$ be the E-graph of a weakly reversible deficiency-zero realization, with positive rate constants, of $N$ with all rate constants equal to $1$. By [Edges of weakly reversible deficiency-zero realizations at different rate constants](independence-of-wr0-realizations-from-the-rate-constants.md), a realization of this kind of $N$ at any other positive rate constants has the same edges, so its rate constants can be put on $G$. If $N$ is also realizable by $G'$, then $G$ and $G'$ realize the same system, and [Uniqueness of weakly reversible deficiency-zero realizations](uniqueness-of-weakly-reversible-deficiency-zero-realizations.md) applies.

## Sources

- N. Buxton, G. Craciun, A. Deshpande, C. Pantea, "Weakly reversible deficiency zero realizations of reaction networks", *Journal of Nonlinear Science* 35(5) (2025), 104, Definition 4.2 and Theorem 4.3, <https://doi.org/10.1007/s00332-025-10200-4> (preprint arXiv:2502.17461).
