/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExactTwoSidedSignTestComplete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-! # Tests for `MathlibExt.Probability.ExactTwoSidedSignTestComplete` -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)
open WantedExt.Probability.ExactTwoSidedSignTestWanted

namespace MathlibExtTest.Probability.ExactTwoSidedSignTestComplete

/-- Nonzero positive test for `hasLaw_positiveCount_and_twoSidedPValue`: with `n = 3` i.i.d.
`Uniform([0, 1])` observations on `Ω = Fin 3 → ℝ` and median `m₀ = 1 / 2`, the positive count
has law `Bin(3, 1 / 2)` and the exact two-sided p-value at `s = 0` is `1 / 4` (from `j ∈ {0, 3}`).
-/
example :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 => ν
    let D : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ω => ω i
    HasLaw (fun ω => (positiveCount (fun i => D i ω) (1 / 2) : ℝ))
      (binomialProbMeasure 3 ⟨1 / 2, by norm_num⟩ : Measure ℝ) μ ∧
    μ.real {ω | |2 * (positiveCount (fun i => D i ω) (1 / 2) : ℝ) - (3 : ℝ)| ≥
      |2 * (0 : ℝ) - (3 : ℝ)|} = 1 / 4 ∧
    twoSidedPValue 3 0 = 1 / 4 := by
  intro ν μ D
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have : NoAtoms ν := by
    refine ⟨fun s hs => ?_⟩
    rcases hs with ⟨hsm, hpos_e, hatom⟩
    have hpos : 0 < (ν s).toReal := ENNReal.toReal_pos hpos_e.ne' (measure_ne_top ν s)
    let f : ℝ → ℝ := fun x => (ν (s ∩ Icc 0 x)).toReal
    have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ |x - y| := by
      have hle : ∀ a b : ℝ, a ≤ b → f b - f a ≤ b - a := by
        intro a b hab
        have hsub : s ∩ Icc 0 b ⊆ (s ∩ Icc 0 a) ∪ Icc a b := by
          intro z ⟨hzs, hz0, hzb⟩
          rcases le_or_gt z a with hza | hza
          · exact Or.inl ⟨hzs, hz0, hza⟩
          · exact Or.inr ⟨hza.le, hzb⟩
        have h1 : ν (s ∩ Icc 0 b) ≤ ν (s ∩ Icc 0 a) + ν (Icc a b) :=
          (measure_mono hsub).trans (measure_union_le _ _)
        have h2 : ν (Icc a b) ≤ ENNReal.ofReal (b - a) := by
          calc
            ν (Icc a b) ≤ volume (Icc a b) := Measure.restrict_le_self _
            _ = ENNReal.ofReal (b - a) := Real.volume_Icc
        have h3 : (ν (s ∩ Icc 0 b)).toReal ≤
            (ν (s ∩ Icc 0 a)).toReal + (ENNReal.ofReal (b - a)).toReal := by
          have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
            ENNReal.ofReal_ne_top⟩) (h1.trans (add_le_add_right h2 _))
          rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top] at this
        rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h3
        linarith
      intro x y
      rcases le_total x y with hxy | hyx
      · have hmono : f x ≤ f y := ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.inter_subset_inter_right s (Set.Icc_subset_Icc_right hxy)))
        rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith [hle x y hxy]
      · have hmono : f y ≤ f x := ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.inter_subset_inter_right s (Set.Icc_subset_Icc_right hyx)))
        rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hle y x hyx
    have hf_cont : Continuous f := by
      rw [Metric.continuous_iff]
      intro x ε hε
      exact ⟨ε, hε, fun y hy => (hf_lip y x).trans_lt hy⟩
    have hf0 : f 0 = 0 := by
      have hsub : s ∩ Icc (0 : ℝ) 0 ⊆ {0} := by
        intro z ⟨_, h0, h1⟩; exact le_antisymm h1 h0
      have h0 : ν (s ∩ Icc (0 : ℝ) 0) = 0 :=
        le_antisymm ((measure_mono hsub).trans (by
          calc
            ν {0} ≤ volume {0} := Measure.restrict_le_self _
            _ = 0 := Real.volume_singleton)) zero_le
      change (ν (s ∩ Icc (0 : ℝ) 0)).toReal = 0
      rw [h0, ENNReal.toReal_zero]
    have hf1 : f 1 = (ν s).toReal := by
      simp only [f, ν, Measure.restrict_apply (hsm.inter measurableSet_Icc),
        Measure.restrict_apply hsm, Set.inter_assoc, Set.inter_self]
    have hmem : (ν s).toReal / 2 ∈ Icc (f 0) (f 1) := by
      rw [hf0, hf1]; constructor <;> linarith
    obtain ⟨x, _, hfx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn
      hmem
    have hne0 : ν (s ∩ Icc 0 x) ≠ 0 := by
      intro h0
      have : f x = 0 := by simp [f, h0]
      linarith
    have hnes : ν (s ∩ Icc 0 x) ≠ ν s := by
      intro heq
      have : f x = (ν s).toReal := by simp [f, heq]
      linarith
    exact (hatom (s ∩ Icc 0 x) Set.inter_subset_left (hsm.inter measurableSet_Icc)).elim
      hne0 hnes
  have : IsProbabilityMeasure μ := inferInstance
  have hMeas : ∀ i, Measurable (D i) := fun i => measurable_pi_apply i
  have hIndep : iIndepFun D μ := iIndepFun_pi fun _ => aemeasurable_id
  have hLaw : ∀ i, HasLaw (D i) ν μ := fun i =>
    ⟨(hMeas i).aemeasurable, (measurePreserving_eval (fun _ : Fin 3 => ν) i).map_eq⟩
  have hMedian : IsMedian ν (1 / 2) := by
    constructor
    · rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
      have hsub : Iic (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h0, _⟩ => ⟨h0, h1⟩, fun ⟨h0, h1⟩ => ⟨h1, h0, by linarith⟩⟩
      rw [hsub, Real.volume_Icc]
      norm_num
    · rw [measureReal_def, Measure.restrict_apply measurableSet_Ici]
      have hsub : Ici (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 := by
        ext x
        simp only [mem_inter_iff, mem_Ici, mem_Icc]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith, h2⟩⟩
      rw [hsub, Real.volume_Icc]
      norm_num
  have hmain := hasLaw_positiveCount_and_twoSidedPValue μ (by norm_num) D hMeas hIndep ν hLaw
    (1 / 2) hMedian
  have hp0 := hmain.2 0 (by norm_num)
  norm_num at hp0
  have hval : twoSidedPValue 3 0 = 1 / 4 := by
    rw [hp0.2]
    have hfilt : (Finset.range 4).filter
        (fun j : ℕ => 3 ≤ |2 * (j : ℝ) - 3|) = {0, 3} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hge⟩
        interval_cases j
        · simp
        · norm_num at hge
        · norm_num at hge
        · simp
      · rintro (rfl | rfl) <;> norm_num
    rw [hfilt, Finset.sum_pair (by decide)]
    norm_num
  refine ⟨hmain.1, ?_, hval⟩
  have hprob : μ.real {ω | 3 ≤ |2 * (positiveCount (fun i => D i ω) (1 / 2) : ℝ) - 3|} =
      1 / 4 := by
    rw [hp0.1, hval]
  simpa using hprob

/-- Genuine negative boundary test (dropping `NoAtoms ν`): with `n = 1`, `Ω = ℝ`,
`ν = Measure.dirac 0` (which has an atom at `0` yet still satisfies `IsProbabilityMeasure ν`
and `IsMedian ν 0`), `μ = ν`, and `D i ω = ω`, all other hypotheses hold, yet `positiveCount`
is identically `0` a.s. (mass `1` at `0`), whereas `Bin(1, 1 / 2)` puts mass `1 / 2 ≠ 1` at `0`,
so `HasLaw` fails. -/
example :
    let ν : Measure ℝ := Measure.dirac 0
    let D : Fin 1 → ℝ → ℝ := fun _ ω => ω
    IsMedian ν 0 ∧
    ¬ HasLaw (fun ω => (positiveCount (fun i => D i ω) 0 : ℝ))
      (binomialProbMeasure 1 ⟨1 / 2, by norm_num⟩ : Measure ℝ) ν := by
  intro ν D
  have hMed : IsMedian ν 0 := by
    constructor <;> (simp [ν, measureReal_def]; norm_num)
  refine ⟨hMed, fun hLaw => ?_⟩
  have h0 : (binomialProbMeasure 1 ⟨1 / 2, by norm_num⟩ : Measure ℝ).real {(0 : ℝ)} = 1 / 2 := by
    change Bin(ℝ, 1, ⟨1 / 2, by norm_num⟩).real {(0 : ℝ)} = 1 / 2
    rw [map_cast_binomial_real_zero]
    norm_num
  have hmeas : Measurable (fun ω : ℝ => (positiveCount (fun i => D i ω) 0 : ℝ)) := by
    have h1 : Measurable (fun ω : ℝ => positiveCount (fun i => D i ω) 0) := by
      have heq : (fun ω : ℝ => positiveCount (fun i => D i ω) 0) =
          fun ω => ∑ _i : Fin 1, if (0 : ℝ) < ω then 1 else 0 := by
        ext ω
        simp only [positiveCount, D, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          one_smul]
        by_cases h : (0 : ℝ) < ω
        · simp [h]
        · simp [h]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun _ _ =>
        Measurable.ite measurableSet_Ioi measurable_const measurable_const
    exact measurable_from_top.comp h1
  have hmap : ν.real ((fun ω => (positiveCount (fun i => D i ω) 0 : ℝ)) ⁻¹' {(0 : ℝ)}) =
      1 / 2 := by
    rw [← map_measureReal_apply hmeas (measurableSet_singleton 0), hLaw.map_eq, h0]
  have hν1 : ν.real ((fun ω => (positiveCount (fun i => D i ω) 0 : ℝ)) ⁻¹' {(0 : ℝ)}) = 1 := by
    rw [measureReal_def, Measure.dirac_apply' (0 : ℝ) (hmeas (measurableSet_singleton 0))]
    have hmem : (0 : ℝ) ∈
        (fun ω => (positiveCount (fun i => D i ω) 0 : ℝ)) ⁻¹' {(0 : ℝ)} := by
      simp [positiveCount, D]
    simp [Set.indicator_of_mem hmem]
  linarith

end MathlibExtTest.Probability.ExactTwoSidedSignTestComplete
