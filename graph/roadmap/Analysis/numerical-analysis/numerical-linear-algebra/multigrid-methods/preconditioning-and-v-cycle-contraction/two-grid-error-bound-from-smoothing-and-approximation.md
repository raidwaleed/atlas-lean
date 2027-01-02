# Two-grid error bound from the smoothing and approximation properties

Consider a [family of two-grid problems](family-of-two-grid-problems.md): real symmetric positive definite system matrices $A_\ell$ of size $n_\ell \times n_\ell$ on the levels $\ell \ge 0$, and for $\ell \ge 1$ real matrices, namely a smoother error matrix $S_\ell$ of size $n_\ell \times n_\ell$, a prolongation $I_{\ell-1}^\ell$ and a restriction $I_\ell^{\ell-1}$ between the levels $\ell - 1$ and $\ell$. Let $\|\cdot\|_2$ be the matrix norm induced by the Euclidean norms. Suppose that the family has [Hackbusch's smoothing property](hackbusch-smoothing-and-approximation-properties.md) and [Hackbusch's approximation property](hackbusch-approximation-property.md). Then there is a nonincreasing function $\delta : \{1, 2, 3, \dots\} \to (0, \infty)$ with $\delta(\nu) \to 0$ as $\nu \to \infty$ such that

$$
\bigl\| \bigl(I - I_{\ell-1}^\ell A_{\ell-1}^{-1} I_\ell^{\ell-1} A_\ell\bigr) S_\ell^\nu \bigr\|_2 \le \delta(\nu) \qquad \text{for all } \ell \ge 1 \text{ and } \nu \ge 1 ,
$$

where $I$ is the identity matrix of size $n_\ell \times n_\ell$.

See [Mesh-independent two-grid multigrid contraction theorem](two-grid-mesh-independent-contraction.md) for the bound with $\eta$ and $C_A$ from the two properties.

## Remarks

The matrix on the left-hand side multiplies the error in $\nu$ smoothing steps followed by a coarse-grid correction with the matrix $A_{\ell-1}$, without postsmoothing. The [two-grid iteration](../two-grid-iteration.md) also has a postsmoothing step, and its coarse matrix is the Galerkin product. This is not part of the formal statement.
