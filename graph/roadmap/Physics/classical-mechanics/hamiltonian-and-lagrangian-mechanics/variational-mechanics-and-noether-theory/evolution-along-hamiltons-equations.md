# Evolution of a smooth function along Hamilton's equations

Let $\{\cdot, \cdot\}$ be the [canonical Poisson bracket](canonical-poisson-bracket-on-phase-space.md) on the phase space $\mathbb{R}^{2n}$ with positions $q = (q^1, \dots, q^n)$ and momenta $p = (p_1, \dots, p_n)$, and let $H$ be a smooth real function on $\mathbb{R}^{2n}$. Let $\gamma(s) = (q(s), p(s))$ be a curve in $\mathbb{R}^{2n}$ that is differentiable at a time $t$ and satisfies Hamilton's equations there:

$$
\dot q^i = \frac{\partial H}{\partial p_i}, \qquad \dot p_i = -\frac{\partial H}{\partial q^i} \qquad (i = 1, \dots, n).
$$

**Theorem.** For every smooth real function $f$ on $\mathbb{R}^{2n}$ the function $s \mapsto f(\gamma(s))$ is differentiable at $t$, and its derivative there is $\{f, H\}(\gamma(t))$.

So $\dot f = \{f, H\}$ along the solutions of Hamilton's equations.

See [Poisson manifolds and Hamiltonian vector fields](poisson-manifold-and-hamiltonian-vector-fields.md) for the Hamiltonian vector field of $H$.

## Proof sketch

By the chain rule the derivative is $\sum_i \bigl(\partial_{q^i} f\, \dot q^i + \partial_{p_i} f\, \dot p_i\bigr)$ at $\gamma(t)$. Inserting Hamilton's equations gives $\sum_i \bigl(\partial_{q^i} f\, \partial_{p_i} H - \partial_{p_i} f\, \partial_{q^i} H\bigr) = \{f, H\}$.

## Sources

- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir functions) (not read; unverified).
