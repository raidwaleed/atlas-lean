/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.WindowLocality
public import MathlibExt.Analysis.FractalUncertainty.DampedMoments
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for translated windows

Use a common envelope to price each window before integrating in its center. The window
itself can be chosen independently at every center, without any measurability hypothesis
on this choice. The bound on truncated inputs uses no decay on the porous set.
-/

open MeasureTheory FourierTransform Real Metric Filter Set
open scoped Convolution

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m F G : E → ℂ} {P : E → ℝ} {A b c p : ℝ}

/-- A continuous integrable window with square-integrable multiplier, inverse transform
supported within `p/2`, modulus at least `1/4` up to radius `b`, common majorant `P`,
and extra exponential damping of rate `c` on `Z` from radius two on. -/
public structure DampingWindow (p b c : ℝ) (P : E → ℝ) (Z : Set E) (m : E → ℂ) : Prop where
  continuous : Continuous m
  integrable : Integrable m
  mem : MemLp m 2
  short : ∀ x, p / 2 < ‖x‖ → 𝓕⁻ m x = 0
  lower : ∀ ξ, ‖ξ‖ ≤ b → 1 / 4 ≤ ‖m ξ‖
  upper : ∀ ξ, ‖m ξ‖ ≤ P ξ
  decay : ∀ ξ ∈ Z, 2 ≤ ‖ξ‖ → ‖m ξ‖ ≤ P ξ * exp (-(c * (‖ξ‖ / log ‖ξ‖)))

/-- Square mass of the spectrum translated by `a` against the squared envelope `P²`. -/
@[expose] public noncomputable def windowCost (P : E → ℝ) (F : E → ℂ) (a : E) : ℝ :=
  ∫ ξ, P ξ ^ 2 * ‖F (ξ + a)‖ ^ 2

/-- Integrating the translated costs of an `L²` spectrum against a square-integrable
envelope gives the product of the two masses. -/
public lemma integral_windowCost (hP : Integrable (fun ξ ↦ P ξ ^ 2)) (hF : MemLp F 2) :
    Integrable (windowCost P F) ∧
    (∫ a, windowCost P F a) = (∫ ξ, P ξ ^ 2) * mass volume F := by
  let f := fun ξ ↦ ‖F ξ‖ ^ 2
  let q := fun ξ ↦ P (-ξ) ^ 2
  have hi : Integrable q := hP.comp_neg
  have hf : Integrable f := hF.norm.integrable_sq
  have he : windowCost P F = q ⋆[ContinuousLinearMap.mul ℝ ℝ] f := by
    funext a
    rw [convolution_mul, ← integral_neg_eq_self]
    simp only [windowCost, q, f, neg_neg, sub_neg_eq_add, add_comm a]
  rw [he, integral_convolution _ hi hf]
  exact ⟨hi.integrable_convolution _ hf, congrArg (· * mass volume F)
    (integral_neg_eq_self (fun ξ ↦ P ξ ^ 2) volume)⟩

private lemma cost_integrable (hP : Continuous P) {C : ℝ} (hb : ∀ ξ, |P ξ| ≤ C)
    (hF : MemLp F 2) (a : E) : Integrable (fun ξ ↦ P ξ ^ 2 * ‖F (ξ + a)‖ ^ 2) := by
  have hi := (hF.comp_measurePreserving
    (measurePreserving_add_right volume a)).norm.integrable_sq
  refine hi.bdd_mul (c := C ^ 2) (hP.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb ξ) _

variable {Z : Set E}

private lemma translated_mem (hw : DampingWindow p b c P Z m) (hF : MemLp F 2)
    {C : ℝ} (hb : ∀ ξ, |P ξ| ≤ C) (a : E) : MemLp (fun ξ ↦ m ξ * F (ξ + a)) 2 := by
  have hf : MemLp (fun ξ ↦ F (ξ + a)) 2 :=
    hF.comp_measurePreserving (measurePreserving_add_right volume a)
  refine hf.of_le_mul (c := C) (hw.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hw.upper ξ).trans ((le_abs_self _).trans (hb ξ)))
    (norm_nonneg _)

/-- A window bounded below by `1/4` on the radius-`b` ball retains at least one
sixteenth of the translated `L²` spectrum's mass there, for bounded envelope `P`. -/
public theorem DampingWindow.retained (hw : DampingWindow p b c P Z m) (hF : MemLp F 2)
    {C : ℝ} (hb : ∀ ξ, |P ξ| ≤ C) (a : E) :
    ballTotal volume b (fun ξ ↦ ‖F ξ‖ ^ 2) a ≤
      16 * mass volume (fun ξ ↦ m ξ * F (ξ + a)) := by
  have hf : MemLp (fun ξ ↦ F (a + ξ)) 2 :=
    hF.comp_measurePreserving (measurePreserving_add_left volume a)
  have hi := translated_mem hw hF hb a
  rw [ballTotal_eq, mass, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (hi.norm.integrable_sq.const_mul 16)
    (Eventually.of_forall fun _ ↦ by positivity) (s := closedBall (0 : E) b))
  refine setIntegral_mono_on hf.norm.integrable_sq.integrableOn
    (hi.norm.integrable_sq.integrableOn.const_mul _) measurableSet_closedBall ?_
  intro ξ hξ
  simp only [norm_mul, mul_pow, ← mul_assoc, add_comm a]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have h := hw.lower ξ (by simpa using mem_closedBall.mp hξ)
  nlinarith

/-- For every `L²` spectrum and a continuous bounded envelope, the inverse transform of
its translated product with a damping window belongs to `L²` and has mass bounded by the
translated cost. The spectrum need not be supported on the damping set. -/
public theorem DampingWindow.unrestricted (hw : DampingWindow p b c P Z m)
    (hP : Continuous P) {C : ℝ} (hb : ∀ ξ, |P ξ| ≤ C) (hF : MemLp F 2) (a : E) :
    MemLp (𝓕⁻ (fun ξ ↦ m ξ * F (ξ + a))) 2 ∧
      mass volume (𝓕⁻ (fun ξ ↦ m ξ * F (ξ + a))) ≤ windowCost P F a := by
  have hi := translated_mem hw hF hb a
  have hf : MemLp (fun ξ ↦ F (ξ + a)) 2 :=
    hF.comp_measurePreserving (measurePreserving_add_right volume a)
  have hi' : Integrable (fun ξ ↦ m ξ * F (ξ + a)) := hw.mem.integrable_mul hf
  refine ⟨(memLp_congr_ae (inverse_ae hi' hi)).mpr (Lp.memLp _), ?_⟩
  rw [mass_inverse_of_integrable hi' hi]
  refine integral_mono hi.norm.integrable_sq (cost_integrable hP hb hF a) (fun ξ ↦ ?_)
  simp only [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw.upper ξ) 2)
    (sq_nonneg _)

/-- With a bounded continuous envelope, a damping window controls every radial Fourier
moment by the same translated cost times the squared derivative weight, provided the
translated spectrum vanishes off `Z` and the positive rate `c` gives the stated bound. -/
public theorem DampingWindow.moments (hw : DampingWindow p b c P Z m) (hc : 0 < c)
    (hP : Continuous P)
    {C : ℝ} (hb : ∀ ξ, |P ξ| ≤ C) (hF : MemLp F 2) (a : E)
    (hs : ∀ ξ, F (ξ + a) ≠ 0 → ξ ∈ Z)
    (ha : ∀ r z : ℝ, 0 ≤ r → z ≤ 0 → (2 ≤ r → z ≤ -(c * (r / log r))) →
      ∀ n : ℕ, (2 * π * r) ^ n * exp z ≤ jetWeight A n) (j : ℕ) :
    (∫ ξ, ((2 * π * ‖ξ‖) ^ j * ‖m ξ * F (ξ + a)‖) ^ 2) ≤
      windowCost P F a * jetWeight A j ^ 2 := by
  rw [windowCost, ← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((cost_integrable hP hb hF a).mul_const _) (Eventually.of_forall fun ξ ↦ ?_)
  by_cases h : F (ξ + a) = 0
  · simp [h]
  obtain ⟨z, hz, hdec, hle⟩ : ∃ z : ℝ, z ≤ 0 ∧ (2 ≤ ‖ξ‖ → z ≤ -(c * (‖ξ‖ / log ‖ξ‖))) ∧
      ‖m ξ‖ ≤ P ξ * exp z := by
    by_cases hr : 2 ≤ ‖ξ‖
    · have hl := log_pos (by linarith : 1 < ‖ξ‖)
      exact ⟨-(c * (‖ξ‖ / log ‖ξ‖)), neg_nonpos.mpr (by positivity), fun _ ↦ le_rfl,
        hw.decay ξ (hs ξ h) hr⟩
    exact ⟨0, le_rfl, fun h' ↦ (hr h').elim, by simpa using hw.upper ξ⟩
  have hP' := (norm_nonneg _).trans (hw.upper ξ)
  have hk : (2 * π * ‖ξ‖) ^ j * ‖m ξ‖ ≤ P ξ * jetWeight A j := by
    refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 * π * ‖ξ‖) ^ j)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha _ _ (norm_nonneg _) hz hdec j) hP'
  simp only [norm_mul, ← mul_assoc, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_eq (by ring)

end FractalUncertainty
