/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Dynamics.Melnikov.OrientedKernel

/-! # Sign, orientation and cutoff tests for the Melnikov integral

The constant and identity fields below test the formulas, not the existence of a saddle loop.
-/

open MathlibExt MeasureTheory Filter Real
open scoped Topology

namespace MelnikovTest

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The identity field has trace two. The oriented weight at time `-1` is `exp 2`,
not `exp (-2)`, regardless of the curve. -/
example (γ : ℝ → E) : melnikovWeight id γ (-1) = exp 2 := by
  simp only [melnikovWeight, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    finrank_euclideanSpace_fin, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Constant velocity has zero divergence and gives unit weight at every orbit time. -/
private theorem constant_weight (v : E) (γ : ℝ → E) (s : ℝ) :
    melnikovWeight (fun _ => v) γ s = 1 := by
  simp [melnikovWeight, fderiv_fun_const]

private def velocity : E → E := fun _ => WithLp.toLp 2 ![1, 0]
private def forcing (u : ℝ) (_ : E) (ε : ℝ) : E := WithLp.toLp 2 ![0, sin u + ε]
private def line (s : ℝ) : E := WithLp.toLp 2 ![s, 0]

/-- Velocity first, forcing second, evaluated at zero perturbation and phase `s-t`. -/
private theorem kernel (s t : ℝ) : melnikovKernel velocity forcing line s t = sin (s - t) := by
  unfold velocity
  rw [melnikovKernel, constant_weight]
  change 1 * (1 * (sin (s - t) + 0) - 0 * 0) = _
  simp

/-- The first offset derivative at zero phase is negative. -/
example : iteratedDeriv 1 (melnikovKernel velocity forcing line 0) 0 = -1 := by
  have hg : ∀ i : Fin 2, ContDiff ℝ (1 : ℕ) (fun u => forcing u (line 0) 0 i) := by
    rw [Fin.forall_fin_two]
    exact ⟨contDiff_const, contDiff_sin.add contDiff_const⟩
  rw [iteratedDeriv_melnikovKernel velocity 0 0 1 hg, melnikovWeight_zero]
  change (-1 : ℝ) ^ 1 * 1 * (1 * iteratedDeriv 1 (fun u => sin u + 0) (0 - 0) -
    0 * iteratedDeriv 1 (fun _ : ℝ => (0 : ℝ)) (0 - 0)) = -1
  simp [iteratedDeriv_one]

/-- Symmetric cutoffs give zero, but adding half a period at the upper end gives two
along whole periods. Thus no independent-cutoff value exists for this periodic forcing. -/
example : (∀ r : ℝ, (∫ s in -r..r, melnikovKernel velocity forcing line s 0) = 0) ∧
    ¬ ∃ M, HasMelnikovIntegral velocity forcing line 0 M := by
  have diag (r : ℝ) : (∫ s in -r..r, melnikovKernel velocity forcing line s 0) = 0 := by
    simp only [kernel, sub_zero, integral_sin, cos_neg, sub_self]
  refine ⟨diag, ?_⟩
  rintro ⟨M, h⟩
  let a := fun n : ℕ => (n : ℝ) * (2 * π)
  have ha : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hl : Tendsto (fun n => -a n) atTop atBot := tendsto_neg_atTop_atBot.comp ha
  have h₀ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 M) := by
    simpa only [diag] using h.cutoffs hl ha
  have h₂ : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 M) := by
    have hcut := h.cutoffs hl (tendsto_atTop_add_const_right _ π ha)
    simpa only [kernel, sub_zero, integral_sin, cos_neg, a, cos_nat_mul_two_pi,
      cos_nat_mul_two_pi_add_pi, sub_neg_eq_add, one_add_one_eq_two] using hcut
  have he : (0 : ℝ) = 2 := (tendsto_nhds_unique tendsto_const_nhds h₀).trans
    (tendsto_nhds_unique h₂ tendsto_const_nhds)
  norm_num at he

/-- With zero forcing the independent limit is zero. The derivative bounds are
consistent at arbitrary finite order, even with different positive rates. -/
example (f : E → E) (γ : ℝ → E) (m : ℕ) (t : ℝ) :
    HasMelnikovIntegral f (fun _ _ _ => 0) γ t 0 ∧
      ∃! M, HasMelnikovIntegral f (fun _ _ _ => 0) γ t M := by
  have h (s : ℝ) : melnikovKernel f (fun _ _ _ => 0) γ s = fun _ => 0 := by
    funext u
    change melnikovWeight f γ s * (f (γ s) 0 * 0 - f (γ s) 1 * 0) = 0
    simp
  have hb : MelnikovBounds f (fun _ _ _ => 0) γ m 0 1 2 := {
    right_pos := zero_lt_one
    left_pos := by norm_num
    phase := fun _ _ => contDiff_const
    measurable := by
      intro j _ u
      simp only [h, iteratedDeriv_fun_const_zero]
      exact aestronglyMeasurable_const
    left := by simp [h]
    right := by simp [h]
  }
  refine ⟨?_, hb.existsUnique t⟩
  simp only [HasMelnikovIntegral, h, intervalIntegral.integral_zero]
  exact tendsto_const_nhds

end

end MelnikovTest
