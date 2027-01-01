# Commutator of Hamiltonian vector fields on a Poisson manifold

Let $(P, \{\cdot, \cdot\})$ be a [Poisson manifold](poisson-manifold.md), and for $h \in C^\infty(P)$ let $X_h$ be the [Hamiltonian vector field](poisson-manifold-and-hamiltonian-vector-fields.md) of $h$, with $X_h(k) = \{k, h\}$ for $k \in C^\infty(P)$.

**Theorem.** For all $f, g \in C^\infty(P)$,

$$
[X_f, X_g] = -X_{\{f, g\}},
$$

where $[X_f, X_g] = X_fX_g - X_gX_f$ is the commutator.

## Proof sketch

For $k \in C^\infty(P)$ one has $(X_fX_g - X_gX_f)(k) = \{\{k, g\}, f\} - \{\{k, f\}, g\} = \{f, \{g, k\}\} + \{g, \{k, f\}\}$ by skew-symmetry. By the Jacobi identity this is $-\{k, \{f, g\}\} = -X_{\{f, g\}}(k)$.

## Sources

- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir functions) (not read; unverified).
