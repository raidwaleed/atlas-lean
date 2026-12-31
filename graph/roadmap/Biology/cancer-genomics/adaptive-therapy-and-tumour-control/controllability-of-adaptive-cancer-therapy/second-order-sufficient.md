# Second-order sufficient optimality condition for chemotactic tumour control

Assume
`Model.Assumptions` ((W1)–(W4), (S1)–(S4), (2.33)–(2.34) on a smooth bounded domain
`Ω ⊂ ℝ³`), (C1)–(C3) and (C4) `b₂ = 0`. Let `ū ∈ U_ad` have strong solution `(μ̄, φ̄, σ̄)` and
adjoint state `(p, q, r)`, satisfy the first-order condition
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for all `u ∈ U_ad`, with `d = (-𝕙(φ̄) p, r)`,
and satisfy the coercivity condition (6.10): for some `δ, τ > 0`,
`D²J_red(ū)[k, k] ≥ δ ‖k‖²_{L²(Q)²}` for every `k` in the `τ`-critical cone `C_τ(ū)`
(`Model.IsSecondOrderCoercive`, with `D²J_red(ū)[k, k]` given by `Model.secondVariation`). Then
there are `ε₁, ε₂ > 0` such that `J(φ, u) ≥ J(φ̄, ū) + ε₁ ‖u - ū‖²_{L²(Q)²}` for every
`u ∈ U_ad` with `‖u - ū‖_{L^∞(Q)²} ≤ ε₂` and every strong solution `(μ, φ, σ)` for `u`. In
particular `ū` is a local minimizer of the reduced cost on `U_ad` in the `L^∞(Q)²` topology.

## Remarks

The source's claims beyond the statement above. Under the same assumptions it proves the following, each stated on its own page:

- the state system is well posed, with solutions separated from the singularities of the potential ([well-posedness of the state system](../chemotactic-phase-field-tumour-control/exists-unique-state-solution.md), Section 2), and the control problem has a minimizer ([existence of an optimal control](../chemotactic-phase-field-tumour-control/exists-optimal-control.md), Section 3);
- the control-to-state map is twice continuously Fréchet differentiable, its derivatives solve the linearized and bilinearized systems ([twice differentiable control-to-state map](../chemotactic-phase-field-tumour-control/exists-control-to-state-cont-diff.md)), and they depend Lipschitz continuously on the control ([Lipschitz dependence of the derivatives](../chemotactic-phase-field-tumour-control/derivatives-lipschitz.md)), Section 4;
- the adjoint system is well posed ([well-posedness of the adjoint system](../chemotactic-phase-field-tumour-control/exists-unique-adjoint-solution.md)), and an optimal control satisfies the first-order condition ([first-order necessary condition](../chemotactic-phase-field-tumour-control/first-order-necessary.md)), which makes it the projection of $-b_0^{-1}\mathbf d$ onto the admissible box ([projection form](../chemotactic-phase-field-tumour-control/satisfies-first-order-condition-iff.md)), Section 5.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (C4), (6.7)–(6.10) and Theorem 6.1.
- Published version: ESAIM Control Optim. Calc. Var. 27 (2021), paper No. 73, pp. 1-46, <https://doi.org/10.1051/cocv/2021072>.
