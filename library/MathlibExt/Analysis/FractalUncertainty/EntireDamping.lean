/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.ContourShift
public import MathlibExt.Analysis.FractalUncertainty.WindowBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real restrictions of rapidly decreasing multipliers

A Cauchy estimate on complex lines gives a common lower-bound radius. Only one fixed
power of decay, above the real dimension, is needed for the common envelope.
-/

open MeasureTheory FourierTransform Real Metric Set Filter

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p C A : ℝ} {F : E × E → ℂ} {n : ℕ}

private lemma near_zero (hC : 0 < C) (hA : 0 < A) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ F : E × E → ℂ, EntireLines F → 1 / 2 ≤ ‖F 0‖ →
      (∀ x y, ‖F (x, y)‖ ≤ C * exp (A * ‖y‖)) → ∀ x, ‖x‖ ≤ b → 1 / 4 ≤ ‖F (x, 0)‖ := by
  let B := C * exp (A * 2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min 1 (1 / (4 * B)), by positivity, min_le_left _ _, ?_⟩
  intro F hf h0 hb x hx
  by_cases hz : x = 0
  · subst x; exact le_trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2) h0
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖x‖⁻¹ • x from rfl, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let f := fun z ↦ F (linePoint 0 v z)
  have hd (z : ℂ) (h : z ∈ closedBall (0 : ℂ) 1) : ‖deriv f z‖ ≤ B := by
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      (hf 0 v).diffContOnCl (C := B) ?_).trans_eq (div_one _)
    intro w hw
    have hw' : |w.im| ≤ 2 := by
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_closedBall, dist_zero_right] at h
      exact (Complex.abs_im_le_norm w).trans (by
        linarith [norm_le_norm_add_norm_sub z w, norm_sub_rev z w])
    refine (hb _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
    rw [norm_smul, hv, Real.norm_eq_abs, mul_one]
    exact mul_le_mul_of_nonneg_left hw' hA.le
  have ht : (‖x‖ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, norm_norm]
    exact hx.trans (min_le_left _ _)
  have he := (convex_closedBall (0 : ℂ) (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hf 0 v z) hd (mem_closedBall_self zero_le_one) ht
  have he' : ‖F (x, 0) - F 0‖ ≤ B * ‖x‖ := by
    simpa [linePoint, v, smul_inv_smul₀ (norm_ne_zero_iff.mpr hz), Prod.mk_zero_zero] using he
  have hx' := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (hx.trans (min_le_right _ _))
  linarith [norm_le_norm_add_norm_sub (F (x, 0)) (F 0)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For positive `p,C` and a natural power `n` above the dimension, the real restriction
of a continuous function entire on real-direction lines and of modulus at least `1/2` at
zero is a damping window if the displayed polynomial and exponential bounds hold. Its
radius and bounded square-integrable envelope depend only on `p,C,n` and the space. -/
public theorem damping_of_entire (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hp : 0 < p) (hC : 0 < C)
    (hn : Module.finrank ℝ E < n) :
    ∃ (b : ℝ) (P : E → ℝ), 0 < b ∧ b ≤ 1 ∧ Continuous P ∧ (∀ ξ, |P ξ| ≤ C) ∧
    Integrable (fun ξ ↦ P ξ ^ 2) ∧ ∀ (Z : Set E) (c : ℝ) (F : E × E → ℂ),
      Continuous F → EntireLines F → 1 / 2 ≤ ‖F 0‖ →
      (∀ x y, ‖F (x, y)‖ * (1 + ‖x‖) ^ n ≤ C * exp (π * p * ‖y‖)) →
      (∀ x ∈ Z, 2 ≤ ‖x‖ → ‖F (x, 0)‖ * (1 + ‖x‖) ^ n ≤ C * exp (-(c * (‖x‖ / log ‖x‖)))) →
      DampingWindow p b c P Z (fun x ↦ F (x, 0)) := by
  let P := fun x : E ↦ C * ((1 + ‖x‖) ^ n)⁻¹
  have hP : Continuous P := by unfold P; fun_prop (disch := intro x; positivity)
  have hP' (x) : |P x| ≤ C := by
    unfold P
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))))
  have hi : Integrable P := (integrable_reciprocal_power hn).const_mul C
  have hsq : Integrable (fun x ↦ P x ^ 2) := by
    simp_rw [sq]
    exact hi.bdd_mul (c := C) hP.aestronglyMeasurable (Eventually.of_forall fun x ↦ hP' x)
  have hA : 0 < π * p := by positivity
  obtain ⟨b, hb, hb', hu⟩ := near_zero (E := E) hC hA
  refine ⟨b, P, hb, hb', hP, hP', hsq, ?_⟩
  intro Z c F hF he h0 h H
  have hc : Continuous (fun x ↦ F (x, 0)) := by fun_prop
  have hm (x) : ‖F (x, 0)‖ ≤ P x := by
    unfold P
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa using h x 0
  refine ⟨hc, hi.mono' hc.aestronglyMeasurable (Eventually.of_forall hm), ?_, ?_,
    hu F he h0 ?_, hm, ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    exact hsq.mono_nonneg (hc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hm x) 2)
  · intro u hdist
    exact inverse_zero_of_type hF he hn hC hA h u (by nlinarith [pi_pos])
  · intro x y
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (norm_nonneg x)) (n := n))).trans (h x y)
  intro x hx hr
  unfold P
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact H x hx hr

end FractalUncertainty
