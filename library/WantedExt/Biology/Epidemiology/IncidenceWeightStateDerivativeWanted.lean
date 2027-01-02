/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.IncidenceWeightIdentification

/-!
# Differentiability of the weights-to-state map of a diffusive SIR model

Mehdaoui and Tilioua's differentiability theorem for the diffusive SIR model with mixed incidence
of `Domains.Biology.Epidemiology.IncidenceWeightIdentification`: the map from the weight simplex
to the strong solution in `L²(Q)³` is Fréchet differentiable, and its derivative in a direction
`θ̃` solves the linearized system.

## References

* M. Mehdaoui and M. Tilioua, "A note on quantifying the contributions of incidence functions in
  spatio-temporal epidemic models", arXiv:2509.09301 (2025),
  <https://doi.org/10.48550/arXiv.2509.09301>, problem formulation and Theorem 2.1 (Section 2).
  Published version: Acta Biotheoretica 74 (2026), 1, <https://doi.org/10.1007/s10441-025-09512-5>.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.Convex.ConstrainedOptimization (simplex)
open Domains.Biology.Epidemiology.IncidenceWeightIdentification

@[expose] public section

namespace WantedExt.Biology.Epidemiology.IncidenceWeightStateDerivativeWanted

/-- **Differentiability of the parameter-to-state map** (Mehdaoui and Tilioua, Theorem 2.1). Let
the model `M` satisfy `M.Assumptions`: `N ∈ {1, 2, 3}`, `Ω ⊂ ℝᴺ` a smooth bounded domain, `T > 0`,
`d₁, d₂, d₃, γ > 0`, candidate incidence functions `f₁, …, f_m` that are nonnegative and
continuously differentiable on `[0, ∞)²` with `fᵢ(0, I) = fᵢ(S, 0) = 0` for `S, I ≥ 0`, and
nonnegative Neumann-`H²` initial data `S₀, I₀, R₀`. Let `F` assign to every weight vector `θ` in
the simplex `U_ad = {θ ∈ ℝᵐ : θᵢ ≥ 0, ∑ᵢ θᵢ = 1}` (`simplex m`) a strong solution
`F θ = (S_θ, I_θ, R_θ)` of the state system (`M.IsStrongSolution θ`). Then for every `θ ∈ U_ad`:

1. **Linearized system.** For every direction `θ̃ ∈ ℝᵐ` the system linearized at `(S_θ, I_θ)`
   (`M.IsLinearizedSolution θ θ̃ S_θ I_θ`: zero initial data, homogeneous Neumann conditions, and
   the partial derivatives of the `fᵢ` evaluated at `(S_θ, I_θ)`) has a solution
   `(S̄, Ī, R̄)`, and any two solutions agree almost everywhere in `Q`.
2. **Fréchet differentiability within `U_ad`.** For every `ε > 0` there is `δ > 0` such that
   for every `θ' ∈ U_ad` with `‖θ' - θ‖ < δ` and every solution `(S̄, Ī, R̄)` of the linearized
   system in the direction `θ' - θ`,
   `‖S_θ' - S_θ - S̄‖_{L²(Q)} + ‖I_θ' - I_θ - Ī‖_{L²(Q)} + ‖R_θ' - R_θ - R̄‖_{L²(Q)} ≤ ε ‖θ' - θ‖`.

Together, `F : U_ad → L²(Q)³` is Fréchet differentiable within `U_ad` at `θ`, and its derivative
in the direction `θ̃` is the solution of the linearized system. `‖θ' - θ‖` is the sup norm of
`ℝᵐ` and the left side is the sum of the three `L²(Q)` norms. They are equivalent to the
Euclidean norm of `ℝᵐ` and to the norm of `L²(Q)³`, so using them does not change Fréchet
differentiability.

The source takes as known that every `θ ∈ U_ad` has a unique global strong solution, bounded in
`L²(0, T; H²) ∩ L^∞(0, T; H¹) ∩ L^∞(Q)` uniformly in `θ`. The statement assumes only that `F`
picks a strong solution for each `θ ∈ U_ad`, and no uniqueness or uniform bound.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation and Theorem 2.1
(Section 2). -/
public theorem_wanted parameterToState_hasFDerivWithin {N m : ℕ} (M : Model N m)
    (hM : M.Assumptions)
    (F : (Fin m → ℝ) → (E N × ℝ → ℝ) × (E N × ℝ → ℝ) × (E N × ℝ → ℝ))
    (hF : ∀ θ ∈ simplex m, M.IsStrongSolution θ (F θ).1 (F θ).2.1 (F θ).2.2) :
    ∀ θ ∈ simplex m,
      (∀ θt : Fin m → ℝ,
        (∃ Sb Ib Rb : E N × ℝ → ℝ, M.IsLinearizedSolution θ θt (F θ).1 (F θ).2.1 Sb Ib Rb) ∧
        ∀ Sb Ib Rb Sb' Ib' Rb' : E N × ℝ → ℝ,
          M.IsLinearizedSolution θ θt (F θ).1 (F θ).2.1 Sb Ib Rb →
          M.IsLinearizedSolution θ θt (F θ).1 (F θ).2.1 Sb' Ib' Rb' →
            Sb =ᵐ[volume.restrict M.Q] Sb' ∧ Ib =ᵐ[volume.restrict M.Q] Ib' ∧
              Rb =ᵐ[volume.restrict M.Q] Rb') ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ' ∈ simplex m, ‖θ' - θ‖ < δ →
        ∀ Sb Ib Rb : E N × ℝ → ℝ,
          M.IsLinearizedSolution θ (θ' - θ) (F θ).1 (F θ).2.1 Sb Ib Rb →
            eLpNorm ((F θ').1 - (F θ).1 - Sb) 2 (volume.restrict M.Q) +
                eLpNorm ((F θ').2.1 - (F θ).2.1 - Ib) 2 (volume.restrict M.Q) +
                  eLpNorm ((F θ').2.2 - (F θ).2.2 - Rb) 2 (volume.restrict M.Q) ≤
              ENNReal.ofReal (ε * ‖θ' - θ‖)

end WantedExt.Biology.Epidemiology.IncidenceWeightStateDerivativeWanted
