# Canonical Poisson bracket on phase space

Let $n \ge 0$ be an integer, and write the points of the phase space $\mathbb{R}^{2n}$ as $(q, p)$ with the positions $q = (q^1, \dots, q^n)$ and the momenta $p = (p_1, \dots, p_n)$. The **canonical bracket** of smooth real functions $f$ and $g$ on $\mathbb{R}^{2n}$ is

$$
\{f, g\} = \sum_{i=1}^n \left( \frac{\partial f}{\partial q^i} \frac{\partial g}{\partial p_i} - \frac{\partial f}{\partial p_i} \frac{\partial g}{\partial q^i} \right).
$$

It makes $\mathbb{R}^{2n}$ a [Poisson manifold](poisson-manifold.md): it is $\mathbb{R}$-bilinear and skew-symmetric and satisfies the Jacobi identity and the Leibniz rule.

See [Evolution of a smooth function along Hamilton's equations](evolution-along-hamiltons-equations.md).

## Remarks

The source's claims beyond the statement above. The bracket belongs to the symplectic form $\omega_0 = \sum_i dq^i \wedge dp_i$. For a smooth function $H$ the [Hamiltonian vector field](poisson-manifold-and-hamiltonian-vector-fields.md) $X_H$ recovers Hamilton's equations: $\dot q^i = X_H(q^i) = \partial_{p_i} H$ and $\dot p_i = X_H(p_i) = -\partial_{q^i} H$. Authors who adopt the opposite sign $\omega_0 = \sum_i dp_i \wedge dq^i$ and keep the definitions $\iota_{X_h}\omega_0 = dh$ and $\{f, g\} = \omega_0(X_f, X_g)$ of [Hamiltonian vector fields and the symplectic Poisson bracket](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md) reverse the sign of the bracket and of $X_h$.

## Proof sketch

The bracket of two smooth functions is smooth, since their partial derivatives are. The bracket is bilinear and skew-symmetric by its formula, and the Leibniz rule is the product rule for the partial derivatives. In the Jacobi identity the terms with second derivatives cancel in pairs, since the second derivatives of a smooth function are symmetric.

## Sources

- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir functions) (not read; unverified).

## Related topics

- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md), which has the opposite sign
- [Hamiltonian vector fields and the symplectic Poisson bracket](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
