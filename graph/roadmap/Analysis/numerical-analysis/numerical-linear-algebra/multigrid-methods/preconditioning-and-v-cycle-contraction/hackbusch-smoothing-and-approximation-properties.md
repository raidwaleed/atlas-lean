# Hackbusch's smoothing property

In Hackbusch's multigrid framework, mesh-independent two-grid convergence splits cleanly into a smoothing property quantifying high-frequency damping by the smoother and an approximation property quantifying coarse-grid correction of smooth error.

Consider a [family of two-grid problems](family-of-two-grid-problems.md): real symmetric positive definite system matrices $A_\ell$ of size $n_\ell \times n_\ell$ on the levels $\ell \ge 0$, and for $\ell \ge 1$ real matrices, namely a smoother error matrix $S_\ell$ of size $n_\ell \times n_\ell$, a prolongation $I_{\ell-1}^\ell$ and a restriction $I_\ell^{\ell-1}$ between the levels $\ell - 1$ and $\ell$. Let $\|\cdot\|_2$ be the matrix norm induced by the Euclidean norms. The family has the smoothing property when there is a nonincreasing function $\eta : \{1, 2, 3, \dots\} \to (0, \infty)$ with $\eta(\nu) \to 0$ as $\nu \to \infty$ such that

$$
\|A_\ell S_\ell^\nu\|_2 \le \eta(\nu)\, \|A_\ell\|_2 \qquad \text{for all } \ell \ge 1 \text{ and } \nu \ge 1 .
$$

The same function $\eta$ serves all levels $\ell$.

See [Hackbusch's approximation property](hackbusch-approximation-property.md) for the condition on the coarse-grid correction, and [Two-grid error bound from the smoothing and approximation properties](two-grid-error-bound-from-smoothing-and-approximation.md) for a consequence of both.

## Remarks

Let $\ell \ge 1$, let $u$ be the solution of a system $A_\ell u = f$ and let $e = u - u_0$ be the error of an approximate solution $u_0$. Then $S_\ell^\nu e$ is the error and $A_\ell S_\ell^\nu e$ the residual after $\nu$ smoothing steps. So the property bounds the Euclidean norm of this residual by $\eta(\nu)\|A_\ell\|_2$ times that of $e$. This is not part of the definition.

## Sources

- [W. Hackbusch, *Multi-Grid Methods and Applications*, Springer, 1985](https://doi.org/10.1007/978-3-662-02427-0), Section 6.1, Sections 6.1.2–6.1.3, pp. 113–114.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6, Sections 6.4–6.5, pp. 161–165.
