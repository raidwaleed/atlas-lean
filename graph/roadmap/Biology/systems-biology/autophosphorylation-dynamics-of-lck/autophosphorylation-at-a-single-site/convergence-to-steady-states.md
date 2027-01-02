# Convergence to steady states in autophosphorylation at a single site

In the [mass-action model of autophosphorylation at a single site](mass-action-model.md) let $C = 0$, so that $d = e = 0$, let $k_1, k_2, k_3, k_4 > 0$ and $k_8 \ge 0$, and let the totals $A$ and $B$ be nonnegative. Then every solution with nonnegative initial concentrations and these totals exists for all $t \ge 0$, stays nonnegative and converges to a steady state as $t \to \infty$. In particular there is no nonconstant periodic solution with nonnegative concentrations.

See also [Bistability of the mass-action system for autophosphorylation at a single site](bistability-of-the-mass-action-system.md).

## Depends on

- [Mass-action model of autophosphorylation at a single site](mass-action-model.md)

## Proof depends on

- [Nagumo's invariance criterion](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions-of-autonomous-systems/invariant-iff-mem-pos-tangent-cone-at.md)
- [Generalized Poincaré–Bendixson theorem](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/planar-limit-set-trichotomy.md)
- [Limit set of a half-orbit in a compact set](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/limit-set-of-a-confined-half-orbit.md)
- [Closedness and invariance of limit sets](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/closed-invariant-limit-sets.md)
- [A nonconstant planar periodic orbit is a Jordan curve](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/periodic-orbit-is-a-jordan-curve.md)
- [Liouville's formula for the principal matrix solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)

## Expansion

- The statement is derived here. A good expansion compares it with Theorem 3 of the source, and states it in Lean.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 3 (Theorem 3 and its proof) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version. The statement and its proof are derived here.
