# Poisson manifolds and Hamiltonian vector fields

Let $(P, \{\cdot, \cdot\})$ be a [Poisson manifold](poisson-manifold.md): a finite-dimensional smooth manifold $P$ equipped with an $\mathbb{R}$-bilinear bracket $\{\cdot, \cdot\} : C^\infty(P) \times C^\infty(P) \to C^\infty(P)$ that is skew-symmetric and satisfies the Jacobi identity and the Leibniz rule $\{fg, h\} = f\{g, h\} + \{f, h\}g$.

For each smooth function $h \in C^\infty(P)$, the **Hamiltonian vector field** $X_h$ is defined by

$$
X_h(f) = \{f, h\} \qquad (f \in C^\infty(P)),
$$

that is, by its action on smooth functions: $X_h$ is the derivation $f \mapsto \{f, h\}$ of the algebra $C^\infty(P)$.

The same definition is used without the assumptions that $P$ is finite-dimensional, that its charts are smoothly compatible and that it has no boundary or corners.

See [Commutator of Hamiltonian vector fields on a Poisson manifold](commutator-of-hamiltonian-vector-fields.md), [Casimir functions of a Poisson manifold](casimir-functions-of-a-poisson-manifold.md), [Canonical Poisson bracket on phase space](canonical-poisson-bracket-on-phase-space.md), [Evolution of a smooth function along Hamilton's equations](evolution-along-hamiltons-equations.md) and [Poisson bivector of a Poisson manifold](poisson-bivector.md).

## Remarks

The source's claims beyond the statement above. On a finite-dimensional smooth manifold $P$ the derivation $X_h$ is a smooth vector field, $X_h \in \mathfrak{X}(P)$, and $X_h(f) = \Pi(df, dh)$ for the Poisson bivector $\Pi$. So $\dot f = \{f, H\}$ along integral curves of $X_H$.

## Sources

- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir functions).
- A. Weinstein, "The local structure of Poisson manifolds", *Journal of Differential Geometry* 18 (1983), 523–557. https://doi.org/10.4310/jdg/1214437787, §1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector fields).
