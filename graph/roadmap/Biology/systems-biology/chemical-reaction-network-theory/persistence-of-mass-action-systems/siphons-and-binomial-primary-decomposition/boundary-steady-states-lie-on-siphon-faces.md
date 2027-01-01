# Boundary steady states lie on siphon faces

Let a chemical reaction network have a finite set $S$ of species and finitely many reactions $y_r \to y'_r$ between complexes $y_r, y'_r \in \mathbb{N}^S$; reactions may be repeated, and reactions $y \to y$ are allowed. For rate constants $k_r > 0$ consider the mass-action system

$$
\dot c = \sum_r k_r\, c^{y_r} (y'_r - y_r), \qquad c^y = \prod_{s \in S} c_s^{y_s}, \quad 0^0 = 1 .
$$

A nonempty set $Z \subseteq S$ is a *siphon* when every reaction whose product complex contains a species of $Z$ has a reactant complex that contains a species of $Z$. Let $V_{\ge 0}(Z) = \{c \in \mathbb{R}^S : c \ge 0,\ c_a = 0 \text{ for all } a \in Z\}$. A *boundary steady state* is a point $\gamma \in \mathbb{R}^S$ with $\gamma \ge 0$ and at least one zero coordinate at which the right-hand side of the system vanishes.

1. A nonempty set $Z \subseteq S$ is a siphon if and only if the face $V_{\ge 0}(Z)$ is forward invariant: for every $\tau > 0$, every solution $c$ of the system on $[0, \tau]$, with one-sided derivatives at the endpoints, that starts in $V_{\ge 0}(Z)$ stays in $V_{\ge 0}(Z)$ on all of $[0, \tau]$.
2. If $\gamma$ is a boundary steady state, then its zero set $\{s \in S : \gamma_s = 0\}$ is a siphon.
3. Suppose that the network is strongly connected, that is, every complex reaches every complex by a directed path of reactions, and that every species has a positive coefficient in some complex. Then a point $\gamma \in \mathbb{R}^S$ with $\gamma \ge 0$ is a boundary steady state if and only if its zero set is a siphon.

See [Steady states in the relative interiors of faces of invariant polyhedra](steady-states-in-relative-interiors-of-faces.md) for the faces of a stoichiometric compatibility class of a complex-balanced system.

## Remarks

- Being a siphon does not depend on the rate constants.
- In item 3 the hypothesis on the species is needed. For $A \rightleftarrows B$ with both rate constants $1$ and a third species $D$ that occurs in no complex, the point with $A = 1$, $B = 2$, $D = 0$ has the zero set $\{D\}$, which is a siphon, but it is not a steady state.

These remarks are not part of the formal statement.

## Proof sketch

1. Let $Z$ be a siphon and $c \in V_{\ge 0}(Z)$. A reaction that produces a species of $Z$ consumes a species of $Z$, so its rate at $c$ is zero, and so is the rate of a reaction that consumes a species of $Z$. Hence the right-hand side vanishes in the coordinates of $Z$, and in any other coordinate that is zero at $c$ it is nonnegative. The field is locally Lipschitz, so the face is forward invariant. Conversely, if some reaction produces a species $z \in Z$ and consumes no species of $Z$, then at the point that is $0$ on $Z$ and $1$ elsewhere the right-hand side is positive in the coordinate $z$, and the solution from this point leaves the face.
2. At a boundary steady state, let $\gamma_z = 0$. The terms of the coordinate $z$ of the right-hand side are nonnegative and add up to zero, so every reaction that produces $z$ has rate zero, that is, it consumes a species that is zero at $\gamma$.
3. Let the zero set of $\gamma$ be a siphon $Z$. Some complex contains a species of $Z$. The siphon condition passes this property from a product complex to the reactant complex, so by strong connectivity every complex contains a species of $Z$, and all reaction rates vanish at $\gamma$. The other direction is 2.

## Sources

- Anne Shiu and Bernd Sturmfels, "Siphons in Chemical Reaction Networks", *Bulletin of Mathematical Biology* 72 (2010), 1448–1463, <https://doi.org/10.1007/s11538-010-9502-y>. Preprint version: arXiv:0904.4529 (2009), Section 2 (definition of siphon, Proposition 2.1, Lemmas 2.2 and 2.3); published in Bulletin of Mathematical Biology 72 (2010), <https://doi.org/10.48550/arXiv.0904.4529>.

## Related topics

- [Is Siphon](siphon-prime-decomposition/is-siphon.md)
