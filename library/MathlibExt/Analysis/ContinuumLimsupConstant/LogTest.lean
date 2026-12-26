/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ContinuumLimsupConstant.Rotation
import MathlibExt.Analysis.ContinuumLimsupConstant.BandEstimate
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Projected variation of a rotating product

Use the logarithm of the scaled function clipped at zero as the periodic test. A low test
value makes the base derivative of the rotating product small. Periodicity reduces the
projection of all the low points to one turn, independently of their winding numbers.
-/

open Complex MeasureTheory Filter Set
open scoped Real ENNReal Topology
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {g : ℂ → ℂ} {A Z b B J K k η e α C : ℝ}

private def testLog (g : ℂ → ℂ) (K J B x y : ℝ) :=
  clip ((Real.exp (K * B) : ℂ) * g (x + y * I)) / ((K + J) * B)

private lemma clip_bound (hB : 0 < B) (hJ : 0 < J) (hK : 0 < K)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (J * B)) :
    clip ((Real.exp (K * B) : ℂ) * z) ≤ (K + J) * B := by
  rw [clip, Real.log_le_iff_le_exp (by positivity), max_le_iff, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨Real.one_le_exp_iff.mpr (by positivity), ?_⟩
  rw [add_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

private lemma log_field (hg : Differentiable ℂ g) (hp : Function.Periodic g (2 * π * I))
    (hB : 0 < B) (hJ : 0 < J) (hK : 0 < K) (hmax : ∀ z : ℂ, z.re ≤ b → ‖g z‖ ≤ Real.exp (J * B)) :
    (∀ x < b, Density (2 * π) (testLog g K J B x)) ∧
      ∀ x < b, ∀ s > 0, testLog g K J B (x - s) ≤ avg s (testLog g K J B x) := by
  have hd : 0 < (K + J) * B := by positivity
  constructor
  · intro x hx
    constructor
    · have hc := hg.continuous
      unfold testLog clip
      fun_prop (disch := positivity)
    · intro y
      have he : (x : ℂ) + ↑(y + 2 * π) * I = (x : ℂ) + ↑y * I + 2 * π * I := by
        push_cast
        ring
      simp only [testLog, he, hp _]
    · intro y
      refine ⟨div_nonneg (Real.log_nonneg (le_max_left _ _)) hd.le, ?_⟩
      exact (div_le_one hd).mpr (clip_bound hB hJ hK (hmax _ (by simpa using hx.le)))
  · intro x hx s hs y
    let G := fun z : ℂ => (Real.exp (K * B) : ℂ) * g (x + y * I + z)
    have ha : Differentiable ℂ G := by unfold G; fun_prop
    have hb (z : ℂ) (hz : z.re ≤ 0) : clip (G z) ≤ (K + J) * B := by
      exact clip_bound hB hJ hK (hmax _ (by simp; linarith))
    have h := div_le_div_of_nonneg_right (clip_le_avg hs (G := G)
      (fun z _ => ha.analyticAt z) hb) hd.le
    unfold avg testLog
    simp_rw [← mul_div_assoc, integral_div]
    have he₁ : (↑(x - s) : ℂ) + y * I = x + y * I + -(s : ℂ) := by push_cast; ring
    have he₂ (u : ℝ) : (x : ℂ) + ↑(y + u) * I = x + y * I + u * I := by push_cast; ring
    simp only [he₁, he₂]
    exact h

private lemma derivative_small (hg : Differentiable ℂ g)
    (hB : 0 < B) (hJ : 0 < J) (hK : 0 < K) (he : 1206 * e * (K + J) ≤ K - k)
    (hmax : ∀ z : ℂ, z.re ≤ b → ‖g z‖ ≤ Real.exp (J * B)) (t : ℝ) {a : ℂ} (ha : ‖a‖ = 1)
    (z : ℂ) (hz : z.re ≤ b) (hl : testLog g K J B z.re z.im ≤ 1206 * e) :
    ‖deriv (fun w => a * rotation g w t) z‖ ≤ 2 * Real.exp (-(k - J) * B) := by
  have hsmall : ‖g z‖ ≤ Real.exp (-k * B) := by
    rw [testLog, Complex.re_add_im, div_le_iff₀ (by positivity), clip,
      Real.log_le_iff_le_exp (by positivity)] at hl
    have hle := (le_max_right _ _).trans hl
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle
    apply le_of_mul_le_mul_left _ (Real.exp_pos (K * B))
    rw [← Real.exp_add]
    exact hle.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right he hB.le]))
  rw [deriv_const_mul _ (rotation_base hg _ _), rotation_deriv hg, norm_mul, ha, one_mul,
    norm_mul, norm_mul, norm_I, one_mul]
  have hl' : ‖g (z - t * I)‖ ≤ Real.exp (J * B) := hmax _ (by simpa using hz)
  have hr' : ‖g (z + t * I)‖ ≤ Real.exp (J * B) := hmax _ (by simpa using hz)
  refine (mul_le_mul hsmall ((norm_sub_le _ _).trans (add_le_add hl' hr'))
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [show -(k - J) * B = -k * B + J * B by ring, Real.exp_add]
  ring

private lemma one_turn (hp : Function.Periodic g (2 * π * I)) {S : Set ℂ}
    (hs : ∀ z ∈ S, z.re ∈ Icc A Z)
    (hflat : ∀ z ∈ S, ∀ w : ℂ, ‖w - z‖ ≤ η * (b - z.re) → ‖g w‖ ≤ Real.exp (-K * B))
    (H : ℂ → ℂ) (hH : Function.Periodic H (2 * π * I)) (J : ℝ) :
    ∃ U : Set ℂ, (∀ z ∈ U, z.re ∈ Icc A Z ∧ z.im ∈ Icc 0 (2 * π)) ∧
      (∀ z ∈ U, ∀ w : ℂ, ‖w - z‖ ≤ η * (b - z.re) → testLog g K J B w.re w.im = 0) ∧
      (fun z => (H z).re) '' S ⊆ (fun z => (H z).re) '' U := by
  let U := {z : ℂ | z.im ∈ Icc 0 (2 * π) ∧ ∃ n : ℤ, z + n • (2 * π * I) ∈ S}
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro z ⟨hz, n, hn⟩
    exact ⟨by simpa [re_zsmul] using hs _ hn, hz⟩
  · rintro z ⟨_, n, hn⟩ w hw
    have h := hflat _ hn (w + n • (2 * π * I)) (by simpa [re_zsmul] using hw)
    rw [hp.zsmul n] at h
    have hle : ‖(Real.exp (K * B) : ℂ) * g w‖ ≤ 1 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, show K * B + -K * B = 0 by ring, Real.exp_zero]
    rw [testLog, Complex.re_add_im, clip, max_eq_left hle, Real.log_one, zero_div]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : (0 : ℝ) < 2 * π) z.im 0
    refine ⟨z - n • (2 * π * I), ⟨?_, n, by simpa⟩, ?_⟩
    · simpa [im_zsmul] using (Ico_subset_Icc_self hn)
    exact congrArg Complex.re ((hH.zsmul n).sub_eq z)

private lemma absorb_linear {d : ℝ} (hd : 0 < d) (C P : ℝ) :
    ∀ᶠ B : ℝ in atTop, 4 * Real.exp (-d * B) * (3 * (P + 2 * (C * B)) + 1) ≤
      Real.exp (-(d / 2) * B) / 4 := by
  have hp : 0 < d / 2 := by positivity
  have ht : Tendsto (fun B : ℝ => d / 2 * B) atTop atTop := tendsto_id.const_mul_atTop hp
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
  have hh : Tendsto (fun B : ℝ => 4 * Real.exp (-(d / 2 * B)) * (3 * (P + 2 * (C * B)) + 1))
      atTop (𝓝 0) := by
    have h := (h₁.const_mul (4 * (3 * P + 1))).add (h₂.const_mul (48 * C / d))
    simp only [Function.comp_def, pow_one, mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun B => ?_)
    field_simp
    ring
  filter_upwards [hh.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with B hb
  rw [show -d * B = -(d / 2) * B + -(d / 2 * B) by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(d / 2) * B)).le]

/-- Let `g` be entire and `2πi`-periodic, `0 < J < k < K`, `η > 0` and `C` real. For all
sufficiently large `B`, suppose `A ≤ Z < b` with `b - A ≤ C B`, and `‖g‖ ≤ exp(J B)` on
`Re ≤ b`. If `S` lies between `A` and `Z` in real part and each closed disk of radius
`η(b - Re z)` about `z ∈ S` has `‖g‖ ≤ exp(-K B)`, the real projection of the rotating product
at any real parameter, multiplied by any unit complex number, has measure at most
`exp (-(k-J) B / 2) / 4` on `S`. -/
public theorem small_projection (hg : Differentiable ℂ g) (hp : Function.Periodic g (2 * π * I))
    (hJ : 0 < J) (hk : J < k) (hK : k < K) (hη : 0 < η) (C : ℝ) :
    ∀ᶠ B : ℝ in atTop, ∀ A Z b : ℝ, A ≤ Z → Z < b → b - A ≤ C * B →
      (∀ z : ℂ, z.re ≤ b → ‖g z‖ ≤ Real.exp (J * B)) → ∀ S : Set ℂ,
      (∀ z ∈ S, z.re ∈ Icc A Z) →
      (∀ z ∈ S, ∀ w : ℂ, ‖w - z‖ ≤ η * (b - z.re) → ‖g w‖ ≤ Real.exp (-K * B)) →
      ∀ t : ℝ, ∀ a : ℂ, ‖a‖ = 1 → volume ((fun z => (a * rotation g z t).re) '' S) ≤
        ENNReal.ofReal (Real.exp (-((k - J) / 2) * B) / 4) := by
  have hK' := (hJ.trans hk).trans hK
  obtain ⟨e, he, he'⟩ := exists_between (div_pos (sub_pos.mpr hK)
    (show 0 < 1206 * (K + J) by positivity))
  have heK : 1206 * e * (K + J) ≤ K - k := by linarith [(lt_div_iff₀ (by positivity)).mp he']
  obtain ⟨α, hα, hα'⟩ := exists_between (show 0 < min (1 / 4 : ℝ) (min (η / 32) (η * e / 8)) by
    positivity)
  obtain ⟨ha, ha'⟩ := lt_min_iff.mp hα'
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ha'
  let P := 2 * (2 * π) + 2 * ((1 + 8 / α) * ((1 + 2 * e) * (2 * π) / e))
  filter_upwards [eventually_gt_atTop 0, absorb_linear (sub_pos.mpr hk) C P] with B hB hlin
  intro A Z b hAZ hZ hw hmax S hs hd t a ha'
  let H := fun w => a * rotation g w t
  have hper : Function.Periodic H (2 * π * I) := by
    intro w
    simp only [H, rotation_periodic hp (t : ℂ) w]
  obtain ⟨U, hu, hflat, hsub⟩ := one_turn hp hs hd H hper J
  obtain ⟨hv, hmean⟩ := log_field hg hp hB hJ hK' hmax
  have hH : Differentiable ℂ H := (rotation_base hg (t : ℂ)).const_mul a
  have hder (z : ℂ) (hz : z.re ∈ Ico A b) :=
    derivative_small hg hB hJ hK' heK hmax t ha' z hz.2.le
  refine (measure_mono hsub).trans ((band_estimate hAZ hZ (by positivity) he hα ha
    (by linarith) (by linarith) hv hmean hu hflat hH (by positivity) hder).trans ?_)
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlin)
  rw [← mul_assoc (2 : ℝ) 2, show (2 : ℝ) * 2 = 4 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold P
  linarith

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
