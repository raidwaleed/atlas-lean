/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.EmptyCavityFieldComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set InnerProductSpace WantedExt.Physics

namespace DomainsTest.Physics.EmptyCavityFieldComplete

/-- Nonzero positive test: open ball `B(0, 2) ⊆ ℝ³` with constant nonzero boundary potential
`V = 5`. Applying `electricField_vanishes_in_emptyCavity` yields `φ = 5` on the closure and
`-∇φ = 0` at the nonzero interior point `(1, 0, 0)`. -/
theorem electricField_vanishes_in_emptyCavity_ball_test :
    let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ => 5
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    x₀ ∈ U ∧ φ x₀ = 5 ∧ -gradient φ x₀ = 0 := by
  intro U φ x₀
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀, Fin.sum_univ_three]
  have hx₀ : x₀ ∈ U := by
    simp [U, Metric.mem_ball, dist_zero_right, hx₀_norm]
  have hne : U.Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨hconst, hgrad⟩ := electricField_vanishes_in_emptyCavity U Metric.isOpen_ball hne
    Metric.isBounded_ball φ continuousOn_const (harmonicOnNhd_const 5) 5 (fun _ _ => rfl)
  exact ⟨hx₀, hconst x₀ (subset_closure hx₀), hgrad x₀ hx₀⟩

/-- Genuine negative boundary test: dropping ONLY `HarmonicOnNhd φ U` by placing a uniform charge
density inside the grounded unit ball `U = B(0, 1)` (`φ(x) = 1 - ‖x‖²` satisfies `IsOpen U`,
`U.Nonempty`, `Bornology.IsBounded U`, `ContinuousOn φ (closure U)`, and `φ = 0` on `frontier U`,
but `Δφ = -6 ≠ 0`), both conclusions fail: `φ(0) = 1 ≠ 0` and `-∇φ(1/2, 0, 0) ≠ 0`. -/
theorem electricField_nonzero_when_not_harmonic :
    let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 1 - ‖x‖ ^ 2
    IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ ContinuousOn φ (closure U) ∧
    (∀ x ∈ frontier U, φ x = 0) ∧
    ¬ (∀ x ∈ closure U, φ x = 0) ∧
    ¬ (∀ x ∈ U, -gradient φ x = 0) := by
  intro U φ
  have hne : U.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hcont : ContinuousOn φ (closure U) :=
    continuousOn_const.sub (continuous_norm.pow 2).continuousOn
  have hfr : ∀ x ∈ frontier U, φ x = 0 := by
    intro x hx
    have hle : ‖x‖ ≤ 1 := by
      have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        Metric.closure_ball_subset_closedBall hx.1
      simpa [Metric.mem_closedBall, dist_zero_right] using hcl
    have hge : ¬ ‖x‖ < 1 := by
      have hx2 := hx.2
      have hnot : x ∉ U := by rwa [Metric.isOpen_ball.interior_eq] at hx2
      simpa [U, Metric.mem_ball, dist_zero_right] using hnot
    have hnorm : ‖x‖ = 1 := le_antisymm hle (not_lt.mp hge)
    simp [φ, hnorm]
  have hnot_const : ¬ (∀ x ∈ closure U, φ x = 0) := by
    intro hall
    have h0 := hall 0 (subset_closure (Metric.mem_ball_self zero_lt_one))
    simp [φ] at h0
  have hnot_grad : ¬ (∀ x ∈ U, -gradient φ x = 0) := by
    intro hall
    let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
    have hx₁_norm : ‖x₁‖ = 1 / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [x₁, Fin.sum_univ_three]
    have hx₁_mem : x₁ ∈ U := by
      simp [U, Metric.mem_ball, dist_zero_right, hx₁_norm]
      norm_num
    have hgrad0 : gradient φ x₁ = 0 := neg_eq_zero.mp (hall x₁ hx₁_mem)
    have hfderiv0 : fderiv ℝ φ x₁ = 0 := by
      have h := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.injective
      exact h (by simpa [gradient] using hgrad0)
    have hdiff : DifferentiableAt ℝ φ x₁ := by
      have hcd : ContDiffAt ℝ 2 φ x₁ := contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
      exact hcd.differentiableAt (by norm_num)
    have hline_deriv : deriv (fun t : ℝ => φ (x₁ + t • x₁)) 0 = 0 := by
      have hγ : HasDerivAt (fun t : ℝ => x₁ + t • x₁) x₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x₁).const_add x₁
      have h0 : x₁ + (0 : ℝ) • x₁ = x₁ := by simp
      have hcomp := (h0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hγ
      have hderiv := hcomp.deriv
      change deriv (fun t : ℝ => φ (x₁ + t • x₁)) 0 = _ at hderiv
      simpa [h0, hfderiv0] using hderiv
    have hline_eq : (fun t : ℝ => φ (x₁ + t • x₁)) = fun t : ℝ => 1 - (1 + t) ^ 2 / 4 := by
      funext t
      have hsmul : x₁ + t • x₁ = (1 + t) • x₁ := by rw [add_smul, one_smul]
      rw [show φ (x₁ + t • x₁) = 1 - ‖(1 + t) • x₁‖ ^ 2 from by simp [φ, hsmul],
        norm_smul, Real.norm_eq_abs, hx₁_norm, mul_pow, sq_abs]
      ring
    have hline_deriv2 : deriv (fun t : ℝ => φ (x₁ + t • x₁)) 0 = -1 / 2 := by
      rw [hline_eq]
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) 0 :=
        (hasDerivAt_const (0 : ℝ) 1).add (hasDerivAt_id 0)
      have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 / 4)
          ((2 * (1 + 0) ^ (2 - 1) * (0 + 1)) / 4) 0 := (h1.pow 2).div_const 4
      have h3 : HasDerivAt (fun t : ℝ => 1 - (1 + t) ^ 2 / 4)
          (0 - (2 * (1 + 0) ^ (2 - 1) * (0 + 1)) / 4) 0 :=
        (hasDerivAt_const (0 : ℝ) 1).sub h2
      rw [h3.deriv]
      norm_num
    linarith
  exact ⟨Metric.isOpen_ball, hne, Metric.isBounded_ball, hcont, hfr, hnot_const, hnot_grad⟩

end DomainsTest.Physics.EmptyCavityFieldComplete
