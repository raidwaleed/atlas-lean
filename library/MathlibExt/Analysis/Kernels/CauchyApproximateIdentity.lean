/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Concentration of the Cauchy–Poisson kernels

Dilation gives a fixed integrable bound for the test integrals. To exclude a limit in
integral norm, subtract the kernel from the pointwise distance to a proposed limit.
The reverse triangle inequality bounds this difference in absolute value by the norm of
the proposed limit, independently of the scale.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal

namespace MathlibExt

/-- **Cauchy–Poisson kernels concentrate at the origin but have no L¹ limit.** For `h > 0`,
`P h x = h / (π * (x² + h²))` on the real line is strictly positive and integrable with
integral one. As `h` tends to zero from the right, integration against `P h` converges to
evaluation at zero for every bounded continuous complex function, and the mass on `|x| > ε`
tends to zero for each `ε > 0`.

No integrable complex function is the limit in integral norm along a positive sequence of
scales tending to zero. This excludes decreasing sequences in particular; the proof does
not require monotonicity. -/
public theorem cauchy_kernel_concentration_no_L1 :
    let P := fun (h x : ℝ) => h / (Real.pi * (x ^ 2 + h ^ 2))
    (∀ h : ℝ, 0 < h → (∀ x, 0 < P h x) ∧ Integrable (P h) ∧ (∫ x, P h x) = 1) ∧
    (∀ f : ℝ → ℂ, Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
      Tendsto (fun h => ∫ x, (P h x : ℂ) * f x) (𝓝[>] 0) (𝓝 (f 0))) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun h => ∫ x in {y | ε < |y|}, P h x) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ g : ℝ → ℂ, Integrable g → ∀ h : ℕ → ℝ, (∀ i, 0 < h i) → Tendsto h atTop (𝓝 0) →
      ¬ Tendsto (fun i => ∫ x, ‖(P (h i) x : ℂ) - g x‖) atTop (𝓝 0) := by
  intro P
  have mass (h : ℝ) (hh : 0 < h) :
      (∀ x, 0 < P h x) ∧ Integrable (P h) ∧ (∫ x, P h x) = 1 := by
    let γ : ℝ≥0 := ⟨h, hh.le⟩
    have hγ : γ ≠ 0 := NNReal.coe_ne_zero.mp hh.ne'
    have he : P h = cauchyPDFReal 0 γ := by
      funext x
      rw [cauchyPDFReal_def 0 γ x, sub_zero, show (γ : ℝ) = h from rfl]
      simp only [P, div_eq_mul_inv, mul_inv]
      ac_rfl
    rw [he]
    exact ⟨cauchyPDF_pos 0 hγ, integrable_cauchyPDFReal 0, integral_cauchyPDFReal_eq_one 0 hγ⟩
  -- Continuity at zero suffices, so this also applies to an indicator of a tail.
  have test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℝ → E) (hf : StronglyMeasurable f) (hc : ContinuousAt f 0)
      (M : ℝ) (hb : ∀ x, ‖f x‖ ≤ M) :
      Tendsto (fun h => ∫ x, P h x • f x) (𝓝[>] 0) (𝓝 (f 0)) := by
    obtain ⟨hpos, hint, hone⟩ := mass 1 one_pos
    have hlim : Tendsto (fun h : ℝ => ∫ z, P 1 z • f (h * z)) (𝓝[>] 0)
        (𝓝 (∫ z, P 1 z • f 0)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z => P 1 z * M)
        ?_ ?_ (hint.mul_const M) ?_
      · exact Eventually.of_forall fun h => hint.aestronglyMeasurable.smul
          (hf.comp_measurable (measurable_const.mul measurable_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun h => ae_of_all _ fun z => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z)]
        exact mul_le_mul_of_nonneg_left (hb _) (hpos z).le
      · refine ae_of_all _ fun z => ?_
        have hz : Tendsto (fun h : ℝ => h * z) (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [zero_mul] using hid.mul_const z
        exact (hc.tendsto.comp hz).const_smul (P 1 z)
    rw [integral_smul_const, hone, one_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have scale (z : ℝ) : P 1 z = h * P h (h * z) := by
      dsimp only [P]
      rw [show (h * z) ^ 2 + h ^ 2 = h ^ 2 * (z ^ 2 + 1) by ring, one_pow]
      field_simp
    calc
      _ = ∫ z, h • (P h (h * z) • f (h * z)) := by simp_rw [scale, smul_smul]
      _ = _ := by
        rw [integral_smul, Measure.integral_comp_mul_left (fun x => P h x • f x),
          abs_of_pos (inv_pos.mpr hh), smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  refine ⟨mass, ?_, ?_, ?_⟩
  · rintro f hf ⟨M, hb⟩
    simpa only [Complex.real_smul] using test f hf.stronglyMeasurable hf.continuousAt M hb
  · intro ε hε
    let S := {x : ℝ | ε < |x|}
    have hs : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
    let f := S.indicator (fun _ => (1 : ℝ))
    have hc : ContinuousAt f 0 := by
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with x hx
      exact (indicator_of_notMem (not_lt.mpr (abs_lt.mpr hx).le : x ∉ S) _).symm
    have hb (x : ℝ) : ‖f x‖ ≤ 1 := by
      by_cases hx : x ∈ S <;> simp [f, hx]
    have h := test f (stronglyMeasurable_const.indicator hs) hc 1 hb
    have hz : f 0 = 0 := indicator_of_notMem (by simp [S, hε.not_gt]) _
    have he (h : ℝ) : (fun x => P h x • f x) = S.indicator (P h) := by
      funext x
      by_cases hx : x ∈ S <;> simp [f, hx]
    simp only [hz, he, integral_indicator hs] at h
    exact h
  · intro g hg h hpos ht hdist
    let K (i : ℕ) (x : ℝ) : ℂ := P (h i) x
    have hK (i : ℕ) : Integrable (K i) := (mass _ (hpos i)).2.1.ofReal
    have normK (i : ℕ) (x : ℝ) : ‖K i x‖ = P (h i) x := by
      rw [show K i x = (P (h i) x : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ((mass _ (hpos i)).1 x)]
    -- The kernel tends to zero off a null singleton, but its integral remains one.
    have lim : Tendsto (fun i => ∫ x, ‖K i x - g x‖ - ‖K i x‖) atTop
        (𝓝 (∫ x, ‖g x‖)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
        (fun i => (((hK i).sub hg).norm.sub (hK i).norm).aestronglyMeasurable) hg.norm ?_ ?_
      · refine fun i => ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs]
        simpa using abs_norm_sub_norm_le (K i x - g x) (K i x)
      · filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
        have hp : Tendsto (fun i => P (h i) x) atTop (𝓝 0) := by
          have hd : Real.pi * (x ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by simp [hx, Real.pi_ne_zero]
          have hdiv := ht.div (tendsto_const_nhds.mul (tendsto_const_nhds.add (ht.pow 2))) hd
          rw [zero_div] at hdiv
          exact hdiv
        have hc : Tendsto (fun i => K i x) atTop (𝓝 0) := by simpa [K] using hp.ofReal
        simpa using (hc.sub_const (g x)).norm.sub hc.norm
    have bad : Tendsto (fun i => ∫ x, ‖K i x - g x‖ - ‖K i x‖) atTop (𝓝 (0 - 1)) := by
      refine (hdist.sub_const 1).congr' (Eventually.of_forall fun i => ?_)
      change (∫ x, ‖K i x - g x‖) - 1 = ∫ x, ‖K i x - g x‖ - ‖K i x‖
      have hsub : Integrable (fun x => ‖K i x - g x‖) := ((hK i).sub hg).norm
      rw [integral_sub hsub (hK i).norm]
      simp_rw [normK, (mass _ (hpos i)).2.2]
    have hnonneg : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun x => norm_nonneg _
    rw [tendsto_nhds_unique lim bad] at hnonneg
    exact (sub_neg.mpr zero_lt_one).not_ge hnonneg

end MathlibExt
