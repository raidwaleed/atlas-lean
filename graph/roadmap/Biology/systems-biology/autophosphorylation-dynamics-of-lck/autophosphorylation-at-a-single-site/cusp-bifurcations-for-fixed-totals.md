# Cusp bifurcations for fixed totals in autophosphorylation at a single site

The notion of a generic cusp bifurcation is that of [Cusp bifurcations in autophosphorylation at a single site](cusp-bifurcations.md). In items 1 and 2 one has $g_{yyy} < 0$ at the cusp, so there are parameters arbitrarily close to it with three hyperbolic steady states close to the given one: the outer two are asymptotically stable, and the middle one is unstable, in the plane a saddle.

1. Let $A, B, k_1, k_4 > 0$ and take $(k_8, K_{M1}) \in (0, \infty)^2$ as the parameters of the reduced equation of the [mass-action model of autophosphorylation at a single site](mass-action-model.md). If $A^2 k_1 < B k_4$, it has a steady state $y > 0$ with a generic cusp bifurcation at exactly one $(k_8, K_{M1})$, and $k_8 > 2k_1$ there. If $A^2 k_1 \ge B k_4$, there is none.
2. Let $A > B > 0$, $k_3, k_8 > 0$ and $0 < K < A - B$, and for each $k_4 > 0$ put $k_2 = (k_3 + k_4)/K$. Then there are $k_1, k_4 > 0$ at which the mass-action system with $C = 0$ and the totals $A$ and $B$, with $(k_1, k_4)$ as parameters, has a steady state with positive $x, y, c, f$ and a generic cusp bifurcation.
3. If $B \ge A > 0$ and $C = 0$, then for all positive rate constants the mass-action system with the totals $A$ and $B$ has at most one steady state with nonnegative concentrations.

See also [Bistability of the reduced equation for autophosphorylation at a single site](bistability-of-the-reduced-equation.md) and [Bistability of the mass-action system for autophosphorylation at a single site](bistability-of-the-mass-action-system.md).

## Proof sketch

In item 1 the cusps of the reduced equation form a curve with the parameter $k_8/k_1 > 2$, along which $B k_4/(A^2 k_1)$ increases from $1$ to $\infty$. In items 2 and 3 a steady state with $y > 0$ is a zero of $k_8 H + k_1 J - B k_4$ with $H = (K + y)x$ and $J = H^2/(y(K + y))$, where $K = (k_3 + k_4)/k_2$. For $0 < K < A - B$ the quotient $-H'/J'$ has a positive maximum on the interval where $y > 0$ and $H' > 0$, which gives the cusp. For $B \ge A$ both $H$ and $J$ decrease where $x \ge 0$.

## Depends on

- [Mass-action model of autophosphorylation at a single site](mass-action-model.md)
- [Cusp bifurcations in autophosphorylation at a single site](cusp-bifurcations.md): the notion of a generic cusp bifurcation.

## Proof depends on

- [Cusp bifurcations in autophosphorylation at a single site](cusp-bifurcations.md): the curve of cusps, and the planar system near a steady state with the eigenvalue $0$.

## Expansion

- The statement is derived here. A good expansion compares it with what Theorems 1 to 3 of the source say on a generic cusp bifurcation, and states it in Lean.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3 (Theorems 1–3) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version. The statement and its proof are derived here.
