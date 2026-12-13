/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import MathlibExt.InformationTheory.MeasurePinsker
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-!
# Exact total-variation distance between shifted real Gaussians

For $\sigma > 0$ and $h \in \mathbb{R}$, let $\Phi(t) = \mathrm{cdf}(\mathcal{N}(0, 1))(t)$ be the
standard normal cumulative distribution function. This module proves Torgersen (1991, Section 7.5)
and Tsybakov (2009, Section 2.4): the supremum total-variation distance between
$\mathcal{N}(0, \sigma^2)$ and $\mathcal{N}(h, \sigma^2)$ is $2\Phi(|h| / (2\sigma)) - 1$,
the $L^1$ total-variation norm `tvDist` is $4\Phi(|h| / (2\sigma)) - 2$, and for $h > 0$ the
supremum is attained at the half-line $[h/2, \infty)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance

namespace WantedExt.Probability.ShiftedGaussianTotalVariationWanted

section Helpers

private lemma gaussianReal_std_map_neg :
    (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
  simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))

private lemma gaussianReal_std_Iic_eq_cdf (t : ℝ) :
    (gaussianReal 0 1).real (Set.Iic t) = cdf (gaussianReal 0 1) t := by
  rw [cdf_eq_real, Measure.real]

private lemma gaussianReal_std_Ici_eq_cdf_neg (t : ℝ) :
    (gaussianReal 0 1).real (Set.Ici t) = cdf (gaussianReal 0 1) (-t) := by
  rw [← gaussianReal_std_Iic_eq_cdf (-t)]
  have hpre : Neg.neg ⁻¹' Set.Iic (-t) = Set.Ici t := by
    ext x; simp [Set.mem_Ici]
  have hmap : (gaussianReal 0 1) (Set.Iic (-t)) = (gaussianReal 0 1) (Set.Ici t) := by
    conv_lhs => rw [← gaussianReal_std_map_neg]
    rw [Measure.map_apply measurable_neg measurableSet_Iic, hpre]
  simp only [Measure.real, hmap]

private lemma gaussianReal_std_Ici_eq_one_sub_cdf (t : ℝ) :
    (gaussianReal 0 1).real (Set.Ici t) = 1 - cdf (gaussianReal 0 1) t := by
  have hcompl : (Set.Iio t)ᶜ = Set.Ici t := Set.compl_Iio
  have hsing : (gaussianReal 0 1) ({t} : Set ℝ) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton t)]
    exact setLIntegral_measure_zero _ _ (by simp)
  have hio : (gaussianReal 0 1) (Set.Iio t) = (gaussianReal 0 1) (Set.Iic t) := by
    have hdiff : Set.Iic t = Set.Iio t ∪ {t} := Set.Iio_union_right.symm
    have hdisj : Disjoint (Set.Iio t) ({t} : Set ℝ) := by
      simp [Set.disjoint_singleton_right]
    rw [hdiff, measure_union hdisj (measurableSet_singleton t), hsing, add_zero]
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iio]
  simp only [Measure.real, hio, ← gaussianReal_std_Iic_eq_cdf]

private lemma cdf_gaussianReal_std_zero :
    cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have h1 := gaussianReal_std_Ici_eq_cdf_neg 0
  have h2 := gaussianReal_std_Ici_eq_one_sub_cdf 0
  simp only [neg_zero] at h1
  linarith

private lemma gaussianReal_shift_eq_map (h σ : ℝ) :
    gaussianReal h (σ ^ 2).toNNReal =
      (gaussianReal 0 1).map (fun z => σ * z + h) := by
  have h1 : (gaussianReal 0 1).map (fun z => σ * z + h) =
      ((gaussianReal 0 1).map (fun z => σ * z)).map (fun x => x + h) := by
    rw [Measure.map_map (measurable_add_const h) (measurable_const_mul σ)]
    rfl
  rw [h1, gaussianReal_map_const_mul, gaussianReal_map_add_const]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg σ)]

private lemma gaussianReal_Ici_eq_std (h σ c : ℝ) (hσ : 0 < σ) :
    (gaussianReal h (σ ^ 2).toNNReal).real (Set.Ici c) =
      (gaussianReal 0 1).real (Set.Ici ((c - h) / σ)) := by
  rw [gaussianReal_shift_eq_map h σ]
  have hmeas : Measurable (fun z : ℝ => σ * z + h) :=
    (measurable_const_mul σ).add measurable_const
  have hpre : (fun z : ℝ => σ * z + h) ⁻¹' Set.Ici c = Set.Ici ((c - h) / σ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, div_le_iff₀ hσ]
    constructor <;> intro hz <;> linarith
  simp only [Measure.real, Measure.map_apply hmeas measurableSet_Ici, hpre]

private lemma isHahnDecomposition_gaussianReal_shift (σ h : ℝ) (hσ : 0 < σ) (hh : 0 < h) :
    IsHahnDecomposition (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal) (Set.Ici (h / 2)) := by
  set v : NNReal := (σ ^ 2).toNNReal
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    simp only [v, Real.coe_toNNReal _ (sq_nonneg σ)]
    positivity
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, NNReal.coe_zero] at hv_pos
    exact lt_irrefl 0 hv_pos
  have hle_pdf : ∀ x : ℝ, h / 2 ≤ x → gaussianPDF 0 v x ≤ gaussianPDF h v x := by
    intro x hx
    simp only [gaussianPDF, gaussianPDFReal, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hge_pdf : ∀ x : ℝ, x < h / 2 → gaussianPDF h v x ≤ gaussianPDF 0 v x := by
    intro x hx
    simp only [gaussianPDF, gaussianPDFReal, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  refine ⟨measurableSet_Ici, ?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero 0 hv_ne, gaussianReal_of_var_ne_zero h hv_ne]
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
      withDensity_apply _ (hB.inter measurableSet_Ici),
      withDensity_apply _ (hB.inter measurableSet_Ici)]
    exact setLIntegral_mono' (hB.inter measurableSet_Ici) fun x hx => hle_pdf x hx.2
  · rw [gaussianReal_of_var_ne_zero 0 hv_ne, gaussianReal_of_var_ne_zero h hv_ne]
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
      withDensity_apply _ (hB.inter measurableSet_Ici.compl),
      withDensity_apply _ (hB.inter measurableSet_Ici.compl)]
    exact setLIntegral_mono' (hB.inter measurableSet_Ici.compl) fun x hx =>
      hge_pdf x (by simpa [Set.mem_Ici] using hx.2)

private lemma totalVariationDist_map_neg {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    totalVariationDist (μ.map Neg.neg) (ν.map Neg.neg) = totalVariationDist μ ν := by
  have hbij : ∀ s : {s : Set ℝ // MeasurableSet s},
      ∃ t : {t : Set ℝ // MeasurableSet t},
        |((μ.map Neg.neg) s.1).toReal - ((ν.map Neg.neg) s.1).toReal| =
          |(μ t.1).toReal - (ν t.1).toReal| := fun s =>
    ⟨⟨Neg.neg ⁻¹' s.1, measurable_neg s.2⟩, by
      rw [Measure.map_apply measurable_neg s.2, Measure.map_apply measurable_neg s.2]⟩
  have hbij' : ∀ t : {t : Set ℝ // MeasurableSet t},
      ∃ s : {s : Set ℝ // MeasurableSet s},
        |(μ t.1).toReal - (ν t.1).toReal| =
          |((μ.map Neg.neg) s.1).toReal - ((ν.map Neg.neg) s.1).toReal| := fun t =>
    ⟨⟨Neg.neg ⁻¹' t.1, measurable_neg t.2⟩, by
      have hinv : Neg.neg ⁻¹' (Neg.neg ⁻¹' t.1) = t.1 := by ext x; simp
      rw [Measure.map_apply measurable_neg (measurable_neg t.2),
        Measure.map_apply measurable_neg (measurable_neg t.2), hinv]⟩
  have hbdd : ∀ (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β],
      BddAbove (Set.range fun s : {s : Set ℝ // MeasurableSet s} =>
        |(α s.1).toReal - (β s.1).toReal|) := by
    intro α β _ _
    refine ⟨(α Set.univ).toReal + (β Set.univ).toReal, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hα : (α s.1).toReal ≤ (α Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top α _) (measure_mono (Set.subset_univ _))
    have hβ : (β s.1).toReal ≤ (β Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top β _) (measure_mono (Set.subset_univ _))
    rw [abs_sub_le_iff]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := β s.1)],
           by linarith [ENNReal.toReal_nonneg (a := α s.1)]⟩
  apply le_antisymm
  · refine ciSup_le fun s => ?_
    obtain ⟨t, ht⟩ := hbij s
    rw [ht]
    exact le_ciSup (hbdd μ ν) t
  · refine ciSup_le fun t => ?_
    obtain ⟨s, hs⟩ := hbij' t
    rw [hs]
    exact le_ciSup (hbdd (μ.map Neg.neg) (ν.map Neg.neg)) s

private lemma totalVariationDist_gaussianReal_shift_pos (σ h : ℝ) (hσ : 0 < σ) (hh : 0 < h) :
    totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal) (gaussianReal h (σ ^ 2).toNNReal) =
      2 * cdf (gaussianReal 0 1) (h / (2 * σ)) - 1 ∧
    |((gaussianReal 0 (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal -
      ((gaussianReal h (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal| =
      totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
        (gaussianReal h (σ ^ 2).toNNReal) := by
  have hhahn := isHahnDecomposition_gaussianReal_shift σ h hσ hh
  have htv :=
    MathlibExt.InformationTheory.MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition hhahn
  have hμ : (gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Ici (h / 2)) =
      1 - cdf (gaussianReal 0 1) (h / (2 * σ)) := by
    rw [gaussianReal_Ici_eq_std 0 σ (h / 2) hσ, gaussianReal_std_Ici_eq_one_sub_cdf]
    congr 2; ring
  have hν : (gaussianReal h (σ ^ 2).toNNReal).real (Set.Ici (h / 2)) =
      cdf (gaussianReal 0 1) (h / (2 * σ)) := by
    rw [gaussianReal_Ici_eq_std h σ (h / 2) hσ, gaussianReal_std_Ici_eq_cdf_neg]
    congr 1; ring
  have hval : totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal) = 2 * cdf (gaussianReal 0 1) (h / (2 * σ)) - 1 := by
    rw [htv, hν, hμ]; ring
  refine ⟨hval, ?_⟩
  have hnn : 0 ≤ totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal) := totalVariationDist_nonneg
  change |(gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Ici (h / 2)) -
      (gaussianReal h (σ ^ 2).toNNReal).real (Set.Ici (h / 2))| = _
  rw [abs_sub_comm, ← htv, abs_of_nonneg hnn]

end Helpers

/-- **Exact total-variation distance between shifted real Gaussians.** For `σ > 0` and `h ∈ ℝ`,
let `Φ(t) = cdf (gaussianReal 0 1) t` be the standard normal cumulative distribution function.
The total-variation distance (supremum of `|μ(B) - ν(B)|` over measurable `B`) between `N(0, σ²)`
and `N(h, σ²)` is `2Φ(|h|/(2σ)) - 1`; equivalently the total-variation (`L¹`) norm is
`4Φ(|h|/(2σ)) - 2`; and for `h > 0` the supremum is attained at the half-line `[h/2, ∞)`.
Gaussian laws are probability measures, so no further hypotheses are needed.

Sources: E. Torgersen, _Comparison of Statistical Experiments_, Cambridge University Press,
1991, Section 7.5, https://doi.org/10.1017/CBO9780511666353; A. B. Tsybakov, _Introduction to
Nonparametric Estimation_, Springer, 2009, Chapter 2, Section 2.4,
https://doi.org/10.1007/b13794. -/
theorem totalVariationDist_gaussianReal_shift (σ h : ℝ) (hσ : 0 < σ) :
    totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal)
      = 2 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 1
    ∧ tvDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal)
      = 4 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 2
    ∧ (0 < h →
      |((gaussianReal 0 (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal
        - ((gaussianReal h (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal|
        = totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
          (gaussianReal h (σ ^ 2).toNNReal)) := by
  have hfirst :
      totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal) (gaussianReal h (σ ^ 2).toNNReal) =
        2 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 1 := by
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · have hpos' : 0 < -h := neg_pos.mpr hneg
      have hsym : totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
            (gaussianReal h (σ ^ 2).toNNReal) =
          totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
            (gaussianReal (-h) (σ ^ 2).toNNReal) := by
        rw [← totalVariationDist_map_neg]
        simp only [gaussianReal_map_neg, neg_zero]
      rw [hsym, (totalVariationDist_gaussianReal_shift_pos σ (-h) hσ hpos').1,
        abs_of_neg hneg]
    · simp [totalVariationDist_self, cdf_gaussianReal_std_zero]
    · rw [(totalVariationDist_gaussianReal_shift_pos σ h hσ hpos).1, abs_of_pos hpos]
  refine ⟨hfirst, ?_, fun hh => (totalVariationDist_gaussianReal_shift_pos σ h hσ hh).2⟩
  rw [MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist, hfirst]
  ring

end WantedExt.Probability.ShiftedGaussianTotalVariationWanted
