/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ChemotacticTumourControl
public import Domains.Biology.CancerGenomics.ChemotacticTumourControlExistsControlToStateContDiff
public import Domains.Biology.CancerGenomics.ChemotacticTumourControlExistsUniqueStateSolution

/-!
# Well-posedness, differentiability and first-order conditions for chemotactic tumour control

Colli, Signori and Sprekels' theorems on the optimal control problem of
`Domains.Biology.CancerGenomics.ChemotacticTumourControl`: the viscous
Cahn–Hilliard–reaction–diffusion tumour system with chemotaxis on a smooth bounded domain
`Ω ⊂ ℝ³` is well posed with strong solutions that stay uniformly inside the interval `(r₋, r₊)`
(Theorem 2.3), the control problem has a minimizer (Theorem 3.1), the linearized and bilinearized
states depend Lipschitz continuously on the control (Theorems 4.5 and 4.9), the adjoint system is
well posed (Theorem 5.2), and every optimal control satisfies the first-order condition (5.9)
(Theorems 5.1 and 5.4). `exists_controlToState_contDiff`, the twice continuous Fréchet
differentiability of the control-to-state map with derivatives given by the linearized and
bilinearized systems (Theorems 4.4, 4.7 and 4.8), is proved in
`Domains.Biology.CancerGenomics.ChemotacticTumourControlExistsControlToStateContDiff`.

`Domains.Biology.CancerGenomics.ChemotacticTumourControlExistsUniqueStateSolution` proves the
well-posedness of the state system (`exists_unique_stateSolution`, Theorem 2.3),
`Domains.Biology.CancerGenomics.ChemotacticTumourControlDerivativesLipschitz` the Lipschitz
estimates (`derivatives_lipschitz`, Theorems 4.5 and 4.9), and
`Domains.Biology.CancerGenomics.ChemotacticAdjoint.WellPosedness` the well-posedness of the adjoint
system (`exists_unique_adjointSolution`, Theorem 5.2). The existence of a minimizer (Theorem 3.1)
and the first-order condition (Theorems 5.1 and 5.4) remain wanted.

The Lipschitz estimates are stated for the `L²(Q)³` norm, which the norm of `𝒱` in (2.3) bounds.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Theorems 2.3, 3.1, 4.4, 4.5, 4.7, 4.8, 4.9, 5.1, 5.2 and 5.4. Published
  version: ESAIM Control Optim. Calc. Var. 27 (2021), paper No. 73,
  <https://doi.org/10.1051/cocv/2021072>.
-/

open MeasureTheory Set

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Existence of an optimal control for the chemotactic tumour model.** Under
`Model.Assumptions` and (C1)–(C3), there are `ū ∈ U_ad` and a strong solution `(μ̄, φ̄, σ̄)` for
`ū` such that `J(φ̄, ū) ≤ J(φ, u)` for every `u ∈ U_ad` and every strong solution `(μ, φ, σ)`
for `u`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 3.1. -/
public theorem_wanted exists_optimalControl (M : Model) (hM : M.Assumptions) (c : CostData)
    (hc : c.Assumptions M) (B : ControlBox) (hB : B.Assumptions M) :
    ∃ ū ∈ M.admissibleControls B, ∃ μb φb σb : SpaceTime → ℝ, M.IsStateSolution ū μb φb σb ∧
      ∀ u ∈ M.admissibleControls B, ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
        M.cost c φb ū ≤ M.cost c φ u

/-- **First-order necessary optimality condition for chemotactic tumour control.** Under
`Model.Assumptions` and (C1)–(C3), if `ū ∈ U_ad` with strong solution `(μ̄, φ̄, σ̄)` minimizes the
cost over `U_ad` and `(p, q, r)` solves the adjoint system, then, with `d = (-𝕙(φ̄) p, r)`,
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for every `u ∈ U_ad`. By
`Model.satisfiesFirstOrderCondition_iff`, `ū` is then the projection of `-b₀⁻¹ d` onto `U_ad`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorems 5.1 and 5.4, (5.3) and
(5.9). -/
public theorem_wanted firstOrder_necessary (M : Model) (hM : M.Assumptions) (c : CostData)
    (hc : c.Assumptions M) (B : ControlBox) (hB : B.Assumptions M) (ū : Control)
    (hū : ū ∈ M.admissibleControls B) (μb φb σb : SpaceTime → ℝ)
    (hy : M.IsStateSolution ū μb φb σb)
    (hopt : ∀ u ∈ M.admissibleControls B, ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
      M.cost c φb ū ≤ M.cost c φ u)
    (p q r : SpaceTime → ℝ) (hadj : M.IsAdjointSolution c ū μb φb σb p q r) :
    M.SatisfiesFirstOrderCondition c B ū φb p r

end WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted
