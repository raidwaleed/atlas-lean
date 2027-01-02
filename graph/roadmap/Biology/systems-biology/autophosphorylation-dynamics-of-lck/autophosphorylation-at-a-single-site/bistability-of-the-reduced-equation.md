# Bistability of the reduced equation for autophosphorylation at a single site

Let $A, B, k_1, k_4, k_8, K_{M1} > 0$ and put $\alpha = k_8/k_1$. Consider the reduced equation of the [mass-action model of autophosphorylation at a single site](mass-action-model.md),

$$
y' = k_1(A-y)^2 + k_8(A-y)\,y - \frac{B k_4\, y}{K_{M1} + y}.
$$

1. Fix $A, B, k_1, k_4$ with $A^2 k_1 < B k_4$. If $k_8$ is sufficiently large and then, for this $k_8$, $K_{M1}$ is sufficiently small, the equation has exactly three steady states $y \ge 0$. They lie in $(0, A)$ and are hyperbolic. The smallest and the largest are asymptotically stable, and the middle one is unstable.
2. Conversely, if the equation has three different steady states $y \ge 0$, then $\alpha > 2$ and $A^2 k_1 < B k_4$.

See also [Bistability from autophosphorylation at a single site](../bistability-from-autophosphorylation-at-a-single-site.md) and [Cusp bifurcations in autophosphorylation at a single site](cusp-bifurcations.md).

## Proof sketch

The steady states $y \ge 0$ are the positive roots of the polynomial

$$
p(y) = (K_{M1} + y)(A - y)\bigl(k_1(A - y) + k_8 y\bigr) - B k_4\, y.
$$

For $k_8 \ge k_1$ they lie in $(0, A)$. In item 1 the polynomial is a cubic with the signs $+, -, +, -$ at four points of $[0, A]$. In item 2 the signs of its coefficients give the two inequalities.

## Depends on

- [Mass-action model of autophosphorylation at a single site](mass-action-model.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Lyapunov's indirect method with existence of solutions](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)
- [Lyapunov's indirect method, instability](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Expansion

- The statement is derived here. A good expansion compares it with Theorems 1 and 2 of the source, and states it in Lean.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3 (Theorems 1 and 2) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version. The statement and its proof are derived here.
