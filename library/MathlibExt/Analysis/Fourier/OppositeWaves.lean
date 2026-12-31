/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Opposite plane waves on a half-line

A nontrivial pair of opposite frequencies cannot decay or have finite square integral
at either end of the real line, even after adding a measurable error tending to zero.
-/

open Complex (exp I)
open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace OppositeWaves

private lemma large_values_on_ray {l : Filter ℝ} [l.NeBot] {s : Set ℝ} {h ε : ℝ}
    (hs : MeasurableSet s) (hs' : s ∈ l) (hvol : ∀ t ∈ l, volume t = ∞)
    (hshift : Tendsto (fun x => x + h) l l) (hε : 0 < ε) {u r : ℝ → ℂ}
    (hu : Continuous u) (hpair : ∀ x, 2 * ε ≤ ‖u x‖ ∨ 2 * ε ≤ ‖u (x + h)‖)
    (hm : Measurable fun x : s => r x.val) (hr : Tendsto r l (𝓝 0)) :
    let f := fun x => u x + r x
    ¬ Tendsto f l (𝓝 0) ∧ (∫⁻ x in s, ENNReal.ofReal (‖f x‖ ^ 2)) = ∞ := by
  intro f
  have hsmall : ∀ᶠ x in l, ‖r x‖ < ε := hr.norm.eventually_lt_const (by simpa)
  have hlarge (x : ℝ) (hx : ‖r x‖ < ε) (hu : 2 * ε ≤ ‖u x‖) : ε ≤ ‖f x‖ := by
    have hle := norm_sub_le (f x) (r x)
    rw [show f x - r x = u x from add_sub_cancel_right ..] at hle
    linarith
  have he : ∀ᶠ x in l, ε ≤ ‖f x‖ ∨ ε ≤ ‖f (x + h)‖ := by
    filter_upwards [hsmall, hshift.eventually hsmall] with x hx hx'
    exact (hpair x).imp (hlarge _ hx) (hlarge _ hx')
  constructor
  · intro hf
    have hlt : ∀ᶠ x in l, ‖f x‖ < ε := hf.norm.eventually_lt_const (by simpa)
    obtain ⟨x, hx, h₁, h₂⟩ := (he.and (hlt.and (hshift.eventually hlt))).exists
    exact hx.elim (not_le.mpr h₁) (not_le.mpr h₂)
  · let F := fun x => ENNReal.ofReal (‖f x‖ ^ 2)
    let b := ENNReal.ofReal (ε ^ 2)
    let E := {x | b ≤ F x} ∩ s
    have hmem (x : ℝ) (hx : x ∈ s) (hfx : ε ≤ ‖f x‖) : x ∈ E :=
      ⟨ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hfx 2), hx⟩
    have hcover : E ∪ (fun x => x + h) ⁻¹' E ∈ l := by
      filter_upwards [he, hs', hshift hs'] with x hx hx₁ hx₂
      exact hx.imp (hmem _ hx₁) (hmem _ hx₂)
    have hE : volume E = ∞ := by
      have hle := measure_union_le (μ := volume) E ((fun x => x + h) ⁻¹' E)
      rw [hvol _ hcover, measure_preimage_add_right, top_le_iff, ENNReal.add_eq_top] at hle
      exact hle.elim id id
    have hF : AEMeasurable F (volume.restrict s) := by
      apply aemeasurable_restrict_of_measurable_subtype hs
      exact (((hu.measurable.comp measurable_subtype_coe).add hm).norm.pow_const 2).ennreal_ofReal
    have hle := mul_meas_ge_le_lintegral₀ hF b
    rw [Measure.restrict_apply' hs, hE, ENNReal.mul_top (by unfold b; positivity)] at hle
    exact top_unique hle

/-- For a nonzero real frequency and complex amplitudes not both zero, the sum of the
opposite plane waves plus a remainder neither tends to zero nor has finite square integral
on either closed half-line, provided the remainder is measurable there and tends to zero
at the corresponding end. The two conclusions use only the hypotheses on their own ray. -/
public theorem opposite_waves_not_square_integrable (k a : ℝ) (c d : ℂ) (r : ℝ → ℂ)
    (hk : k ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    let f := fun x : ℝ => c * exp ((k * x : ℝ) * I) + d * exp ((-(k * x) : ℝ) * I) + r x
    (Measurable (fun x : Ici a => r x.val) → Tendsto r atTop (𝓝 0) →
      ¬ Tendsto f atTop (𝓝 0) ∧ (∫⁻ x in Ici a, ENNReal.ofReal (‖f x‖ ^ 2)) = ∞) ∧
    (Measurable (fun x : Iic a => r x.val) → Tendsto r atBot (𝓝 0) →
      ¬ Tendsto f atBot (𝓝 0) ∧ (∫⁻ x in Iic a, ENNReal.ofReal (‖f x‖ ^ 2)) = ∞) := by
  let u := fun x : ℝ => c * exp ((k * x : ℝ) * I) + d * exp ((-(k * x) : ℝ) * I)
  let h := (π / 2) / k
  let ε := √(‖c‖ ^ 2 + ‖d‖ ^ 2) / 2
  have hε : 0 < ε := by
    unfold ε
    rcases hcd with hc | hd <;> positivity
  have hu : Continuous u := by unfold u; fun_prop
  -- Shifting by a quarter period turns the sum of the two terms into i times their difference.
  have hpair (x : ℝ) : 2 * ε ≤ ‖u x‖ ∨ 2 * ε ≤ ‖u (x + h)‖ := by
    let p := c * exp ((k * x : ℝ) * I)
    let q := d * exp ((-(k * x) : ℝ) * I)
    have harg : k * (x + h) = k * x + π / 2 := by
      rw [mul_add, mul_div_cancel₀ _ hk]
    have hshift : u (x + h) = I * (p - q) := by
      dsimp only [u, p, q]
      rw [harg, neg_add, ← neg_div]
      simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
        add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I]
      ring
    have hsum : ‖u x‖ ^ 2 + ‖u (x + h)‖ ^ 2 = 2 * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
      rw [hshift, norm_mul, Complex.norm_I, one_mul, show u x = p + q from rfl,
        parallelogram_law_with_norm ℂ]
      simp only [p, q, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [show 2 * ε = √(‖c‖ ^ 2 + ‖d‖ ^ 2) by unfold ε; ring,
      Real.sqrt_le_iff, Real.sqrt_le_iff]
    rcases le_total (‖u x‖ ^ 2) (‖u (x + h)‖ ^ 2) with hle | hle
    · exact .inr ⟨norm_nonneg _, by linarith⟩
    · exact .inl ⟨norm_nonneg _, by linarith⟩
  constructor
  · apply large_values_on_ray measurableSet_Ici (Ici_mem_atTop a) _
      (tendsto_atTop_add_const_right _ h tendsto_id) hε hu hpair
    intro t ht
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp ht
    exact top_unique (Real.volume_Ici.symm.le.trans (measure_mono (show Ici b ⊆ t from hb)))
  · apply large_values_on_ray measurableSet_Iic (Iic_mem_atBot a) _
      (tendsto_atBot_add_const_right _ h tendsto_id) hε hu hpair
    intro t ht
    obtain ⟨b, hb⟩ := mem_atBot_sets.mp ht
    exact top_unique (Real.volume_Iic.symm.le.trans (measure_mono (show Iic b ⊆ t from hb)))

end OppositeWaves
