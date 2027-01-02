/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ConcaveROCMonotonePredictiveValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for concave ROC curves and monotone predictive values

On the unit square with the uniform law, let `X` be the first coordinate and `D` the event that the
second coordinate is smaller than the first. The risk function is `R x = x`. The hypotheses of the
theorem hold, and it gives `PPV c ≥ P(D)` for the cut-off `c = 1/2`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open WantedExt.Biology.Epidemiology.ConcaveROCMonotonePredictiveValuesWanted

/-- The uniform law on `[0, 1]`. -/
private noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

private theorem unif_Iio {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : unif (Iio x) = ENNReal.ofReal x := by
  rw [unif, Measure.restrict_apply measurableSet_Iio, show Iio x ∩ Icc 0 1 = Ico 0 x from ?_,
    Real.volume_Ico, sub_zero]
  ext y
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hx.2⟩⟩

private theorem noAtoms_unif : NoAtoms unif := by
  set μ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  refine noAtoms_iff_forall_exists.2 fun A hA hpos => ?_
  set φ : ℝ → ℝ := fun t => μ.real (A ∩ Iic t) with hφ
  have hup : ∀ s t, s ≤ t → φ t ≤ φ s + (t - s) := by
    intro s t hst
    have hsub : A ∩ Iic t ⊆ (A ∩ Iic s) ∪ Ioc s t := by
      rintro x ⟨hxA, hxt⟩
      by_cases hxs : x ≤ s
      · exact Or.inl ⟨hxA, hxs⟩
      · exact Or.inr ⟨lt_of_not_ge hxs, hxt⟩
    have h1 : μ.real (Ioc s t) ≤ t - s := by
      have : μ.real (Ioc s t) ≤ volume.real (Ioc s t) := by
        rw [hμ, measureReal_restrict_apply measurableSet_Ioc]
        exact measureReal_mono inter_subset_left (by simp)
      simpa [Real.volume_real_Ioc_of_le hst] using this
    calc φ t ≤ μ.real (A ∩ Iic s ∪ Ioc s t) := measureReal_mono hsub
      _ ≤ μ.real (A ∩ Iic s) + μ.real (Ioc s t) := measureReal_union_le _ _
      _ ≤ φ s + (t - s) := by rw [hφ]; linarith
  have hmono : Monotone φ := fun s t h =>
    measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 h))
  have hcont : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul fun s t => ?_).continuous (K := 1)
    rcases le_total s t with h | h
    · have := hup s t h; have := hmono h
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm,
        abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have := hup t s h; have := hmono h
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
  have h0 : φ (-1) = 0 := by
    have : A ∩ Iic (-1 : ℝ) ∩ Icc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.2, h.2.1]
    show μ.real (A ∩ Iic (-1)) = 0
    rw [hμ, measureReal_restrict_apply (hA.inter measurableSet_Iic), this, measureReal_empty]
  have h2 : φ 2 = μ.real A := by
    have : A ∩ Iic (2 : ℝ) ∩ Icc 0 1 = A ∩ Icc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith [h3.2]⟩, h3⟩
    show μ.real (A ∩ Iic 2) = μ.real A
    rw [hμ, measureReal_restrict_apply (hA.inter measurableSet_Iic), this,
      measureReal_restrict_apply hA]
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2) hcont.continuousOn
    (show μ.real A / 2 ∈ Icc (φ (-1)) (φ 2) from ⟨by rw [h0]; positivity, by rw [h2]; linarith⟩)
  refine ⟨A ∩ Iic t, inter_subset_left, hA.inter measurableSet_Iic, ?_, ?_⟩
  · have : 0 < μ.real (A ∩ Iic t) := by rw [show μ.real (A ∩ Iic t) = φ t from rfl, ht]; positivity
    exact (ENNReal.toReal_pos_iff.1 this).1
  · have : μ.real (A ∩ Iic t) < μ.real A := by
      rw [show μ.real (A ∩ Iic t) = φ t from rfl, ht]; linarith
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this

private def disease : Set (ℝ × ℝ) := {ω | ω.2 < ω.1}

private theorem measurableSet_disease : MeasurableSet disease :=
  measurableSet_lt measurable_snd measurable_fst

private theorem map_fst : (unif.prod unif).map Prod.fst = unif := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem risk (B : Set ℝ) (hB : MeasurableSet B) :
    (unif.prod unif).real (disease ∩ Prod.fst ⁻¹' B) =
      ∫ ω in Prod.fst ⁻¹' B, ω.1 ∂(unif.prod unif) := by
  have h1 : ∀ᵐ x ∂unif, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h2 := setIntegral_map (μ := unif.prod unif) (g := Prod.fst) (f := fun x : ℝ => x) hB
    aestronglyMeasurable_id measurable_fst.aemeasurable
  rw [map_fst] at h2
  rw [← h2, integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_ae (h1.mono fun x hx => hx.1)) aestronglyMeasurable_id, measureReal_def,
    Measure.prod_apply (measurableSet_disease.inter (measurable_fst hB)), ← lintegral_indicator hB]
  congr 1
  refine lintegral_congr_ae (h1.mono fun x hx => ?_)
  by_cases hxB : x ∈ B
  · have h : Prod.mk x ⁻¹' (disease ∩ Prod.fst ⁻¹' B) = Iio x := by
      ext y
      simp [disease, hxB]
    rw [indicator_of_mem hxB, ← unif_Iio hx, ← h]
  · have h : Prod.mk x ⁻¹' (disease ∩ Prod.fst ⁻¹' B) = ∅ := by
      ext y
      simp [hxB]
    rw [indicator_of_notMem hxB, ← measure_empty (μ := unif), ← h]

private theorem prevalence : (unif.prod unif).real disease = 1 / 2 := by
  have h := risk univ MeasurableSet.univ
  have h2 := integral_map (μ := unif.prod unif) (f := fun x : ℝ => x) measurable_fst.aemeasurable
    aestronglyMeasurable_id
  rw [map_fst] at h2
  rw [preimage_univ, inter_univ, setIntegral_univ, ← h2] at h
  rw [h, unif, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

-- the hypotheses hold for the unit square, and the positive predictive value is at least `1/2`
example : 1 / 2 ≤ ((unif.prod unif)[|{ω | 1 / 2 < ω.1}]).real disease := by
  have hc : (unif.prod unif).real {ω | 1 / 2 < ω.1} = 1 / 2 := by
    have h := map_measureReal_apply (μ := unif.prod unif) measurable_fst
      (measurableSet_Ioi (a := (1 / 2 : ℝ)))
    rw [map_fst, unif, measureReal_restrict_apply measurableSet_Ioi,
      show Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 from ?_, Real.volume_real_Ioc_of_le] at h
    · exact h.symm.trans (by norm_num)
    · norm_num
    · ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (one_half_pos.trans h.1).le, h.2⟩⟩
  have hna : NoAtoms ((unif.prod unif).map Prod.fst) := by
    rw [map_fst]
    exact noAtoms_unif
  have h := (concaveROC_monotonePredictiveValues (unif.prod unif) disease measurableSet_disease
    (by rw [prevalence]; norm_num) (by rw [prevalence]; norm_num) Prod.fst measurable_fst hna
    (fun x => x) risk strictMono_id).2.2.1 (1 / 2) (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  exact prevalence.symm.le.trans h.1
