# Bistability of the mass-action system for autophosphorylation at a single site

In the [mass-action model of autophosphorylation at a single site](mass-action-model.md) let $C = 0$, so that $d = e = 0$, and

$$
k_1 = k_3 = 1, \quad k_2 = 200, \quad k_4 = 3, \quad k_8 = 10, \quad A = 2, \quad B = 1.
$$

Then the system has exactly three steady states with nonnegative concentrations and these totals. Their concentrations $y_1, y_2, y_3$ of the phosphorylated form satisfy

$$
0 < y_1 < \tfrac{1}{10} < y_2 < \tfrac{2}{5} < y_3 < 1.
$$

On the plane of states with these totals, the steady states with $y_1$ and $y_3$ are asymptotically stable, and the one with $y_2$ is a hyperbolic saddle.

By [Cusp bifurcations for fixed totals in autophosphorylation at a single site](cusp-bifurcations-for-fixed-totals.md), for every choice of totals with $0 < B < A$ there are rate constants, which depend on the totals, with three steady states of these kinds. For $B \ge A > 0$ there are none.

See also [Bistability from autophosphorylation at a single site](../bistability-from-autophosphorylation-at-a-single-site.md), [Cusp bifurcations in autophosphorylation at a single site](cusp-bifurcations.md) and [Convergence to steady states in autophosphorylation at a single site](convergence-to-steady-states.md).

## Remarks

The source's claims beyond the statement above. The source carries the three steady states of the reduced equation over to the full system by geometric singular perturbation theory (Theorem 3) (not read; unverified).

## Depends on

- [Mass-action model of autophosphorylation at a single site](mass-action-model.md)

## Proof depends on

- [Cusp bifurcations for fixed totals in autophosphorylation at a single site](cusp-bifurcations-for-fixed-totals.md): the sentence on other totals.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Lyapunov's indirect method with existence of solutions](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)

## Expansion

- The statement is derived here by a direct computation. A good expansion compares it with Theorem 3 of the source, and states it in Lean.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3 (Theorem 3) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version. The statement and its proof are derived here.
