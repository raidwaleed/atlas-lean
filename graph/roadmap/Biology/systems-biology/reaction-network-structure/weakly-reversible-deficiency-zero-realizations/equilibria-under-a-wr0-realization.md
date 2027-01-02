# Positive equilibria of a network realized by a weakly reversible deficiency-zero network

Let $N$ be a [reaction network](../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md) with $n$ species and finitely many reactions $y_r \to y'_r$ between complexes in $\mathbb{R}^n$. Let $G$ be a [weakly reversible deficiency-zero E-graph](weakly-reversible-deficiency-zero-e-graph.md) in $\mathbb{R}^n$ such that $N$ is [realizable by](realizability-of-a-reaction-network-by-another.md) $G$, and let $H_G$ be the span of the vectors $y' - y$ for the edges from $y$ to $y'$ of $G$. Then for all rate constants $\kappa_r > 0$ on $N$ and every $x_0 \in \mathbb{R}^n_{>0}$ there is exactly one $x \in \mathbb{R}^n_{>0}$ with $x - x_0 \in H_G$ and

$$
\sum_r \kappa_r\, x^{y_r} (y'_r - y_r) = 0, \qquad x^y = \prod_{i=1}^n x_i^{y_i} \text{ with real exponents.}
$$

See [Stability of equilibria under a weakly reversible deficiency-zero realization](stability-under-a-wr0-realization.md) for the dynamics near such a point.

## Remarks

The space $H_G$ is the stoichiometric subspace $H_N$ of $N$, so the sets $(x_0 + H_G) \cap \mathbb{R}^n_{>0}$ are the positive stoichiometric classes of $N$. The inclusion $H_N \subseteq H_G$ follows from [Reaction cones of a realizing network](reaction-cones-of-a-realizing-network.md). Conversely, take a realization of $N$ by $G$ with positive rate constants. The coefficient vectors of the functions $x^y$ in the common vector field lie in $H_N$. Because $G$ is weakly reversible, they span $H_G$: the weighted Laplacian of $G$ has rank $|V| - \ell$, with the number $|V|$ of vertices and the number $\ell$ of linkage classes, so its image is the span of the vectors $e_{y'} - e_y$ for the edges from $y$ to $y'$ of $G$. This is not part of the formal statement.

## Sources

- N. Buxton, G. Craciun, A. Deshpande, C. Pantea, "Weakly reversible deficiency zero realizations of reaction networks", *Journal of Nonlinear Science* 35(5) (2025), 104, Section 1 and Theorem 2.4, <https://doi.org/10.1007/s00332-025-10200-4> (preprint arXiv:2502.17461).

## Related topics

- [Deficiency-zero theorem, weakly reversible case](../complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium.md): for networks with complexes in $\mathbb{N}^S$ that are themselves weakly reversible of deficiency zero.
