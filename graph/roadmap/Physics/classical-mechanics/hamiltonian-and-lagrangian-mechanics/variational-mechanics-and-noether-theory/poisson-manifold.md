# Poisson manifold

A smooth **Poisson manifold** $(P, \{\cdot, \cdot\})$ is a finite-dimensional smooth manifold $P$ equipped with an $\mathbb{R}$-bilinear bracket $\{\cdot, \cdot\} : C^\infty(P) \times C^\infty(P) \to C^\infty(P)$ satisfying, for all $f, g, h \in C^\infty(P)$:

1. Skew-symmetry: $\{f, g\} = -\{g, f\}$.
2. Jacobi identity: $\{f, \{g, h\}\} + \{g, \{h, f\}\} + \{h, \{f, g\}\} = 0$.
3. Leibniz derivation rule: $\{fg, h\} = f\{g, h\} + \{f, h\}g$.

Here $C^\infty(P)$ is the algebra of the smooth real functions on $P$. The same definition is used without the assumptions that $P$ is finite-dimensional, that its charts are smoothly compatible and that it has no boundary or corners.

See [Poisson manifolds and Hamiltonian vector fields](poisson-manifold-and-hamiltonian-vector-fields.md), [Canonical Poisson bracket on phase space](canonical-poisson-bracket-on-phase-space.md) and [Poisson bivector of a Poisson manifold](poisson-bivector.md).

## Remarks

The source's claims beyond the statement above. A Poisson manifold equips $C^\infty(P)$ with a skew-symmetric Lie bracket obeying the Leibniz rule, generalizing symplectic phase spaces to degenerate brackets such as Lie–Poisson structures.

## Sources

- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir functions) (not read; unverified).
- A. Weinstein, "The local structure of Poisson manifolds", *Journal of Differential Geometry* 18 (1983), 523–557. https://doi.org/10.4310/jdg/1214437787, §1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector fields) (not read; unverified).
