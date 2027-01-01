# Cusp bifurcations in autophosphorylation at a single site

A scalar equation $y' = g(y, \mu)$ with $g$ of class $C^4$ and parameters $\mu \in \mathbb R^2$ has a *generic cusp bifurcation* of steady states at $(y^*, \mu^*)$ if $g = g_y = g_{yy} = 0$ and $g_{yyy} \ne 0$ there, and the map $\mu \mapsto (g, g_y)(y^*, \mu)$ has an invertible derivative at $\mu^*$. A planar system of class $C^4$ in the state and the parameters $\mu \in \mathbb R^2$ has one at a steady state if the Jacobian matrix there has the eigenvalue $0$ and a negative eigenvalue, and the scalar equation on a centre manifold $c = M(y, \mu)$ of class $C^4$ in the state and the parameters has one, where $(y, c)$ are the coordinates of the plane. Then there are parameters arbitrarily close to $\mu^*$ with three hyperbolic steady states close to the given one. If $g_{yyy} < 0$ there, as in both items below, the outer two are asymptotically stable, and the middle one is unstable, in the plane a saddle.

1. Let $A, k_1, k_4, k_8 > 0$ and take $(K_{M1}, B) \in (0, \infty)^2$ as the parameters of the reduced equation of the [mass-action model of autophosphorylation at a single site](mass-action-model.md). If $k_8 > 2k_1$, it has a steady state $y > 0$ with a generic cusp bifurcation at exactly one $(K_{M1}, B)$, and there for exactly one $y$, which lies in $(0, A)$. If $k_8 \le 2k_1$, there is none.
2. Let $A, k_1, k_3 > 0$ and $k_8 > 2k_1$. For every sufficiently small $B > 0$ there are $k_2, k_4 > 0$ at which the mass-action system with $C = 0$ and the totals $A$ and $B$, with $(k_2, k_4)$ as parameters, has a steady state with positive $x, y, c, f$ and a generic cusp bifurcation.

See also [Cusp bifurcations for fixed totals in autophosphorylation at a single site](cusp-bifurcations-for-fixed-totals.md), [Bistability of the reduced equation for autophosphorylation at a single site](bistability-of-the-reduced-equation.md) and [Bistability of the mass-action system for autophosphorylation at a single site](bistability-of-the-mass-action-system.md).

## Proof sketch

A cubic $a y^3 + b y^2 + c y + d$ with real coefficients and $a \ne 0$ has a triple root if and only if $b^3 = 27 a^2 d$ and $c^3 = 27 a d^2$. Item 1 applies this kind of comparison of coefficients to the cubic obtained from the reduced equation by clearing the denominator. In item 2 the equation for the steady states depends smoothly on $y$, $K_{M1}$, $B k_4$ and $B$, also at $B = 0$, where it is that of item 1; so the cusp continues to small $B > 0$.

## Depends on

- [Mass-action model of autophosphorylation at a single site](mass-action-model.md)

## Proof depends on

- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Expansion

- The statement is derived here. A good expansion compares it with what Theorems 1 to 3 of the source say on a generic cusp bifurcation, and gives the centre manifold of a planar steady state with one zero eigenvalue a page of its own.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3 (Theorems 1–3) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version. The statement and its proof are derived here.
