/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.PitotStaticSpeedComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

namespace DomainsTest.Physics.PitotStaticSpeedComplete

open WantedExt.Physics

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate projection onto the first axis of `ℝ³`. -/
private noncomputable def proj0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- First standard basis vector in `ℝ³`. -/
private noncomputable def e0 : E3 := EuclideanSpace.single 0 1

/-- Linear stagnation flow `u(x) = (-x₀, 0, 0)` along the first axis. -/
private noncomputable def uFlow : E3 →L[ℝ] E3 := (-proj0).smulRight e0

/-- Streamline `γ(t) = (exp (-t), 0, 0)` for `uFlow`. -/
private noncomputable def γFlow (t : ℝ) : E3 := Real.exp (-t) • e0

private lemma e0_norm : ‖e0‖ = 1 := by
  simp [e0]

private lemma proj0_e0 : proj0 e0 = 1 := by
  simp [proj0, e0]

private lemma uFlow_γ (t : ℝ) : uFlow (γFlow t) = (-Real.exp (-t)) • e0 := by
  simp [uFlow, γFlow, proj0_e0]

private lemma γFlow_integral : IsIntegralCurveOn γFlow (fun _ => uFlow) Set.univ := by
  intro t _
  have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [mul_neg, mul_one] using (hasDerivAt_neg t).exp
  have h2 : HasDerivAt γFlow ((-Real.exp (-t)) • e0) t := h1.smul_const e0
  rw [← uFlow_γ t] at h2
  exact h2.hasDerivWithinAt

private lemma fderiv_uFlow_apply (t : ℝ) :
    (fderiv ℝ (fun x => uFlow x) (γFlow t)) (uFlow (γFlow t)) = Real.exp (-t) • e0 := by
  rw [uFlow.fderiv]
  simp [uFlow, γFlow, proj0_e0]

/-- Concrete nonzero positive test: 1D stagnation flow `u(x) = (-x₀, 0, 0)` with density `ρ = 2`,
static pressure `p = 9`, speed `V = 1 > 0` at `a = 0`, and stagnation pressure `p₀ = 10`. -/
example :
    (10 : ℝ) - 9 = 2 * (1 : ℝ) ^ 2 / 2 ∧
    (1 : ℝ) = Real.sqrt (2 * (10 - 9) / 2) ∧
    0 ≤ (10 : ℝ) - 9 ∧
    (∀ W : ℝ, (0 ≤ W ∧ (10 : ℝ) - 9 = 2 * W ^ 2 / 2) ↔ W = 1) ∧
    ((1 : ℝ) = 0 ↔ (10 : ℝ) = 9) := by
  let P : E3 → ℝ := fun x => 10 - (proj0 x) ^ 2
  let Φ : E3 → ℝ := fun _ => 0
  have hP : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ P (γFlow t) := by
    intro t _
    have hsq : DifferentiableAt ℝ (fun x => proj0 x * proj0 x) (γFlow t) :=
      proj0.differentiableAt.mul proj0.differentiableAt
    convert (differentiableAt_const 10).sub hsq using 1
    ext x
    simp [P, sq]
  have hEuler : ∀ t ∈ (Set.univ : Set ℝ),
      @inner ℝ _ _ (uFlow (γFlow t)) ((fderiv ℝ (fun x => uFlow x) (γFlow t)) (uFlow (γFlow t))) +
        (1 / 2) * (fderiv ℝ P (γFlow t)) (uFlow (γFlow t)) +
        (fderiv ℝ Φ (γFlow t)) (uFlow (γFlow t)) = 0 := by
    intro t _
    have hPderiv : HasFDerivAt P ((-2 * proj0 (γFlow t)) • proj0) (γFlow t) := by
      have hsq : HasFDerivAt (fun x => proj0 x * proj0 x)
          (proj0 (γFlow t) • proj0 + proj0 (γFlow t) • proj0) (γFlow t) :=
        proj0.hasFDerivAt.mul proj0.hasFDerivAt
      have hsub := (hasFDerivAt_const (10 : ℝ) (γFlow t)).sub hsq
      convert hsub using 1
      · ext x; simp [P, sq]
      · ext v; simp; ring
    have hΦderiv : fderiv ℝ Φ (γFlow t) = 0 := (hasFDerivAt_const (0 : ℝ) (γFlow t)).fderiv
    rw [fderiv_uFlow_apply, hPderiv.fderiv, hΦderiv, uFlow_γ]
    simp [inner_smul_left, inner_smul_right, e0_norm, proj0_e0, γFlow]
    ring
  have hexp_neg : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact ideal_incompressible_pitot_static_speed (fun x => uFlow x) P Φ 2 1 9 10
    (by norm_num) (by norm_num) γFlow Set.univ isOpen_univ isPreconnected_univ γFlow_integral
    (fun t _ => uFlow.differentiableAt) hP (fun t _ => differentiableAt_const 0) hEuler
    0 trivial (by simp [P, γFlow, proj0_e0]; norm_num)
    (by simp [uFlow_γ, e0_norm])
    (fun n => (n : ℝ)) (fun _ => trivial)
    (by
      have h : Filter.Tendsto (fun n : ℕ => 10 - (Real.exp (-(n : ℝ))) ^ 2)
          Filter.atTop (nhds (10 - (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.sub (hexp_neg.pow 2)
      simpa [P, γFlow, proj0_e0] using h)
    (by
      have h : ∀ n : ℕ, ‖uFlow (γFlow (n : ℝ))‖ = Real.exp (-(n : ℝ)) := fun n => by
        rw [uFlow_γ, norm_smul, e0_norm, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos (Real.exp_pos _)]
      simpa only [h] using hexp_neg)
    (by simp [Φ])

/-- Genuine negative boundary test: dropping `hpotential` (with `Φ(x) = -x₀` and
`P(x) = 10 - x₀² + 2x₀`, which still satisfies the Euler balance everywhere on `γFlow`) gives
`p = 11` at `a = 0` and `p₀ = 10` at stagnation, so `p₀ - p = -1 ≠ 1 = ρ * V² / 2`. -/
example :
    let P : E3 → ℝ := fun x => 10 - (proj0 x) ^ 2 + 2 * proj0 x
    let Φ : E3 → ℝ := fun x => -proj0 x
    (∀ t ∈ (Set.univ : Set ℝ),
      @inner ℝ _ _ (uFlow (γFlow t)) ((fderiv ℝ (fun x => uFlow x) (γFlow t)) (uFlow (γFlow t))) +
        (1 / 2) * (fderiv ℝ P (γFlow t)) (uFlow (γFlow t)) +
        (fderiv ℝ Φ (γFlow t)) (uFlow (γFlow t)) = 0) ∧
    P (γFlow 0) = 11 ∧
    ‖uFlow (γFlow 0)‖ = 1 ∧
    Filter.Tendsto (fun n : ℕ => P (γFlow (n : ℝ))) Filter.atTop (nhds 10) ∧
    (10 : ℝ) - 11 ≠ 2 * (1 : ℝ) ^ 2 / 2 := by
  intro P Φ
  have hexp_neg : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine ⟨?_, by simp [P, γFlow, proj0_e0]; norm_num, by simp [uFlow_γ, e0_norm], ?_,
    by norm_num⟩
  · intro t _
    have hPderiv : HasFDerivAt P ((-2 * proj0 (γFlow t) + 2) • proj0) (γFlow t) := by
      have hsq : HasFDerivAt (fun x => proj0 x * proj0 x)
          (proj0 (γFlow t) • proj0 + proj0 (γFlow t) • proj0) (γFlow t) :=
        proj0.hasFDerivAt.mul proj0.hasFDerivAt
      have hlin : HasFDerivAt (fun x => 2 * proj0 x) ((2 : ℝ) • proj0) (γFlow t) :=
        proj0.hasFDerivAt.const_mul 2
      have h1 := ((hasFDerivAt_const (10 : ℝ) (γFlow t)).sub hsq).add hlin
      convert h1 using 1
      · ext x; simp [P, sq]
      · ext v; simp; ring
    have hΦderiv : HasFDerivAt Φ (-proj0) (γFlow t) := proj0.hasFDerivAt.neg
    rw [fderiv_uFlow_apply, hPderiv.fderiv, hΦderiv.fderiv, uFlow_γ]
    simp [inner_smul_left, inner_smul_right, e0_norm, proj0_e0, γFlow]
    ring
  · have h : Filter.Tendsto
        (fun n : ℕ => 10 - (Real.exp (-(n : ℝ))) ^ 2 + 2 * Real.exp (-(n : ℝ)))
        Filter.atTop (nhds (10 - (0 : ℝ) ^ 2 + 2 * 0)) :=
      (tendsto_const_nhds.sub (hexp_neg.pow 2)).add (hexp_neg.const_mul 2)
    simpa [P, γFlow, proj0_e0] using h

end DomainsTest.Physics.PitotStaticSpeedComplete
