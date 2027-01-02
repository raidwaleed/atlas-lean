# Poisson bivector of a Poisson manifold

Let $P$ be a finite-dimensional smooth manifold with an $\mathbb{R}$-bilinear, skew-symmetric bracket $\{\cdot, \cdot\} : C^\infty(P) \times C^\infty(P) \to C^\infty(P)$ that satisfies the Leibniz rule $\{fg, h\} = f\{g, h\} + \{f, h\}g$.

**Theorem.**

1. There is a unique smooth bivector field $\Pi \in \Gamma(\Lambda^2 TP)$ such that $\{f, g\} = \Pi(df, dg)$ for all $f, g \in C^\infty(P)$.
2. The Jacobi identity of the bracket is equivalent to the vanishing of the Schouten–Nijenhuis bracket $[\Pi, \Pi]_S = 0$. So $(P, \{\cdot, \cdot\})$ is a [Poisson manifold](poisson-manifold.md) exactly when $[\Pi, \Pi]_S = 0$; then $\Pi$ is called its *Poisson bivector*, and the [Hamiltonian vector field](poisson-manifold-and-hamiltonian-vector-fields.md) of $h \in C^\infty(P)$ is given by $X_h(f) = \Pi(df, dh)$.
3. The bundle map $\Pi^\sharp : T^*P \to TP$ is defined by $\langle \beta, \Pi^\sharp(\alpha) \rangle = \Pi(\alpha, \beta)$ for $\alpha, \beta \in T^*_x P$. If $(P, \{\cdot, \cdot\})$ is a Poisson manifold and $\Pi^\sharp$ is an isomorphism at every point, $\Pi$ inverts to a $2$-form $\omega$: there is a unique $2$-form $\omega$ with $\omega(\Pi^\sharp(\alpha), \Pi^\sharp(\beta)) = \Pi(\alpha, \beta)$ for all $\alpha, \beta \in T^*_xP$ and $x \in P$, so that $\omega(X_f, X_g) = \{f, g\}$ for all $f, g \in C^\infty(P)$. It is closed and nondegenerate, so $(P, \omega)$ is a symplectic manifold.

## Depends on

- [Poisson manifold](poisson-manifold.md)
- [Poisson manifolds and Hamiltonian vector fields](poisson-manifold-and-hamiltonian-vector-fields.md)

## Proof depends on

None.

## Expansion

By the Leibniz rule the bracket is a derivation in each argument, so $\{f, g\}(x)$ depends only on $df_x$ and $dg_x$, which gives item 1. Compare the three items with the two sources, and $\omega$ with the symplectic form of [Canonical Poisson bracket on phase space](canonical-poisson-bracket-on-phase-space.md).

## Sources

- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir functions) (not read; unverified).
- A. Weinstein, "The local structure of Poisson manifolds", *Journal of Differential Geometry* 18 (1983), 523–557. https://doi.org/10.4310/jdg/1214437787, §1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector fields) (not read; unverified).
