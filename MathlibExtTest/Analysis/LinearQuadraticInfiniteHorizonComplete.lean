/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LinearQuadraticInfiniteHorizonComplete
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for `MathlibExt.Analysis.LinearQuadraticInfiniteHorizonComplete`

Positive nonzero test on the 1D integrator `ẋ = u` with `Q = I, R = I` (exact Riccati solution
`P = I`, nonzero optimal cost `9` from `x = 3`, and closed-loop stability), plus a genuine
negative boundary test showing that dropping controllability (`ẋ = x`, `B = 0`, `Q = I, R = I`)
destroys existence of a positive semidefinite solution to the algebraic Riccati equation.
-/

namespace MathlibExtTest.Analysis.LinearQuadraticInfiniteHorizonComplete

open Filter MeasureTheory Set
open scoped ENNReal Topology

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Positive nonzero test: 1D integrator `A = 0, B = I, Q = I, R = I` has unique PSD Riccati
solution `P = I`, nonzero optimal cost `9` from `x = 3`, and closed-loop decay to `0`. -/
example :
    ∃ (flow : ℝ → ℝ →L[ℝ] ℝ) (P : ℝ →L[ℝ] ℝ),
      flow 0 = 0 ∧ P 1 = 1 ∧
      IsLeast {z : ℝ≥0∞ | ∃ u ξ,
        (LocallyIntegrableOn u (Ici (0 : ℝ)) volume ∧ ContinuousOn ξ (Ici (0 : ℝ)) ∧
          ∀ t ∈ Ici (0 : ℝ), ξ t = (3 : ℝ) + ∫ s in (0 : ℝ)..t, (0 : ℝ →L[ℝ] ℝ) (ξ s) + u s) ∧
        (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (⟪u t, u t⟫ + ⟪ξ t, ξ t⟫) ∂volume) = z}
        (ENNReal.ofReal 9) ∧
      (∀ ξ : ℝ → ℝ,
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt ξ
            (((0 : ℝ →L[ℝ] ℝ) + (ContinuousLinearMap.id ℝ ℝ).comp
              (-((ContinuousLinearMap.id ℝ ℝ).comp
                ((ContinuousLinearMap.id ℝ ℝ).adjoint.comp P)))) (ξ t)) (Ici 0) t) →
        Tendsto ξ atTop (𝓝 0)) := by
  let A : ℝ →L[ℝ] ℝ := 0
  let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let Q : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let R : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hctrl : MathlibExt.Analysis.Control.IsControllableOn A B 1 := by
    intro x₀ x₁
    refine ⟨fun _ => x₁ - x₀, continuous_const, fun t => x₀ + t * (x₁ - x₀), by simp, ?_, by ring⟩
    intro t
    have hd : HasDerivAt (fun s : ℝ => x₀ + s * (x₁ - x₀)) (0 + 1 * (x₁ - x₀)) t :=
      (hasDerivAt_const t x₀).add ((hasDerivAt_id t).mul_const (x₁ - x₀))
    simpa [A, B] using hd
  have hQ : Q.adjoint = Q := ContinuousLinearMap.adjoint_id
  have hQnn : ∀ x : ℝ, 0 ≤ ⟪x, Q x⟫ := fun x => by
    simp only [Q, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hQpos : ∀ x : ℝ, x ≠ 0 → 0 < ⟪x, Q x⟫ := fun x hx => by
    simp only [Q, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  obtain ⟨flow, P, hflow, _, _, _, _, hPnn, hPare, hopt, hstab⟩ :=
    WantedExt.Analysis.LinearQuadraticInfiniteHorizonWanted.continuous_lqr_infinite_horizon
      A B Q R R hQ hQnn hQ hQpos
      (ContinuousLinearMap.id_comp _) (ContinuousLinearMap.id_comp _) hctrl
  have hP1_eq : P 1 = 1 := by
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hPare
    simp only [A, B, Q, R, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_zero, map_zero, add_apply, neg_apply, zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_zero] at h1
    have hPP : P (P 1) = (P 1) ^ 2 := by
      have hsmul := P.map_smul (P 1) (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hsmul
      linarith [sq (P 1)]
    have hnn1 : 0 ≤ P 1 := by
      have := hPnn 1
      simpa only [RCLike.inner_apply, conj_trivial, mul_one] using this
    rw [hPP] at h1
    nlinarith
  have hP3 : ⟪(3 : ℝ), P 3⟫ = 9 := by
    have h3 : P 3 = 3 * P 1 := by
      have := P.map_smul (3 : ℝ) (1 : ℝ)
      simpa [smul_eq_mul] using this
    rw [h3, hP1_eq, RCLike.inner_apply, conj_trivial]
    norm_num
  refine ⟨flow, P, hflow.1, hP1_eq, ?_, (hstab hQpos).2⟩
  have h3_opt := (hopt 3).1
  rw [hP3] at h3_opt
  simpa only [A, B, Q, R, ContinuousLinearMap.id_apply] using h3_opt

/-- Genuine negative boundary test: when controllability fails (`A = I, B = 0, Q = I, R = I`),
all self-adjointness and positivity hypotheses hold, yet no positive semidefinite solution `P`
to the algebraic Riccati equation `-P B R⁻¹ B* P + P A + A* P + Q = 0` exists. -/
example :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let B : ℝ →L[ℝ] ℝ := 0
    let Q : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let R : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ¬ ∃ P : ℝ →L[ℝ] ℝ,
      (∀ x : ℝ, 0 ≤ ⟪x, P x⟫) ∧
      -(P.comp (B.comp (R.comp (B.adjoint.comp P)))) + P.comp A + A.adjoint.comp P + Q = 0 := by
  intro A B Q R ⟨P, hPnn, hPare⟩
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hPare
  simp only [A, B, Q, R, ContinuousLinearMap.adjoint_id, map_zero,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp, add_apply, zero_apply,
    ContinuousLinearMap.id_apply, neg_zero, zero_add] at h1
  have hnn1 : 0 ≤ P 1 := by
    have := hPnn 1
    simpa only [RCLike.inner_apply, conj_trivial, mul_one] using this
  linarith

end MathlibExtTest.Analysis.LinearQuadraticInfiniteHorizonComplete
