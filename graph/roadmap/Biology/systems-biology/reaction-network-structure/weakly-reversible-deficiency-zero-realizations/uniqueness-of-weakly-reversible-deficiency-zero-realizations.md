# Uniqueness of weakly reversible deficiency-zero realizations

Let $G$ and $G'$ be [weakly reversible deficiency-zero E-graphs](weakly-reversible-deficiency-zero-e-graph.md) in $\mathbb{R}^n$, with rate constants $k_e > 0$ on the edges of $G$ and $k'_e > 0$ on the edges of $G'$. Suppose that $(G', k')$ is a [realization](realization-of-a-mass-action-system.md) of $(G, k)$, that is,

$$
\sum_{y \to y' \text{ in } G} k_{y \to y'}\, x^y (y' - y) = \sum_{y \to y' \text{ in } G'} k'_{y \to y'}\, x^y (y' - y) \qquad \text{for all } x \in \mathbb{R}^n_{>0},
$$

where $x^y = \prod_{i=1}^n x_i^{y_i}$ with real exponents. Then for all $y, y' \in \mathbb{R}^n$, the graph $G$ has an edge from $y$ to $y'$ if and only if $G'$ has one, and in that case the two edges have the same rate constant.

See [Edges of weakly reversible deficiency-zero realizations at different rate constants](independence-of-wr0-realizations-from-the-rate-constants.md) for the realizations of a network at different rate constants.

## Remarks

- The graphs $G$ and $G'$ can differ in vertices without edges.
- Two realizations of one mass-action system have the same vector field on $\mathbb{R}^n_{>0}$. So every mass-action system with real complexes has, up to vertices without edges, at most one realization by a weakly reversible deficiency-zero E-graph with positive rate constants.

These remarks are not part of the formal statement.

## Proof sketch

The functions $x^y$ for distinct $y$ are linearly independent on $\mathbb{R}^n_{>0}$, so for every $y$ the vector $w_y = \sum_{y \to y'} k_{y \to y'} (y' - y)$ is the same for both systems. Let $U$ be the set of the vertices of $G$ that have an edge. By weak reversibility each of them is the source of an edge. Because the deficiency is zero, the vertices of each linkage class are affinely independent, so $w_y \ne 0$ exactly for $y \in U$, and $U$ is the same for both graphs. Let $W$ be the matrix with the columns $w_y$, $y \in U$. Because the deficiency is zero, $\ker W$ is the kernel of the weighted Laplacian of the graph on $U$, and by weak reversibility this kernel has a basis of nonnegative vectors, one for each linkage class with an edge and positive exactly on that class. These vectors span the extreme rays of the cone of the nonnegative vectors in $\ker W$, so $W$ determines the linkage classes. Finally, by affine independence $w_y$ has only one expression as a linear combination of the vectors $y' - y$ with $y' \ne y$ in the linkage class of $y$. Its nonzero coefficients give the edges from $y$ and their rate constants.

## Sources

- N. Buxton, G. Craciun, A. Deshpande, C. Pantea, "Weakly reversible deficiency zero realizations of reaction networks", *Journal of Nonlinear Science* 35(5) (2025), 104, Propositions 3.4–3.5, Theorem 3.6, <https://doi.org/10.1007/s00332-025-10200-4> (preprint arXiv:2502.17461).
