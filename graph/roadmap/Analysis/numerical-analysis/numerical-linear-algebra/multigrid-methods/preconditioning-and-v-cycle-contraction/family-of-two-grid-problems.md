# Family of two-grid problems

A family of two-grid problems consists of the following data, for levels $\ell = 0, 1, 2, \dots$

1. Dimensions $n_0 \le n_1 \le n_2 \le \cdots$, integers $n_\ell \ge 0$. Level $\ell$ has the Euclidean space $V_\ell = \mathbb{R}^{n_\ell}$, and for $\ell \ge 1$ the space $V_{\ell-1}$ is regarded as the subspace of $V_\ell$ on which all coordinates after the first $n_{\ell-1}$ vanish.
2. Mesh sizes $h_\ell > 0$.
3. For every $\ell \ge 0$, a real symmetric positive definite system matrix $A_\ell$ of size $n_\ell \times n_\ell$.
4. For every $\ell \ge 1$, a real matrix $S_\ell$ of size $n_\ell \times n_\ell$, the error propagation matrix of one smoothing step on level $\ell$.
5. For every $\ell \ge 1$, a real matrix $I_{\ell-1}^\ell$ of size $n_\ell \times n_{\ell-1}$, the prolongation from $V_{\ell-1}$ to $V_\ell$, and a real matrix $I_\ell^{\ell-1}$ of size $n_{\ell-1} \times n_\ell$, the restriction from $V_\ell$ to $V_{\ell-1}$.

No relation between these data is required beyond the stated ones: the mesh sizes need not decrease, the prolongation need not be the inclusion $V_{\ell-1} \subseteq V_\ell$, and $A_{\ell-1}$ need not be the Galerkin product $I_\ell^{\ell-1} A_\ell I_{\ell-1}^\ell$.

See [Hackbusch's smoothing property](hackbusch-smoothing-and-approximation-properties.md) and [Hackbusch's approximation property](hackbusch-approximation-property.md) for two conditions on such a family, and [Two-grid iteration](../two-grid-iteration.md) for the iteration on one pair of grids.

## Sources

- [W. Hackbusch, *Multi-Grid Methods and Applications*, Springer, 1985](https://doi.org/10.1007/978-3-662-02427-0), Section 6.1, Sections 6.1.2–6.1.3, pp. 113–114.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6, Sections 6.4–6.5, pp. 161–165.
