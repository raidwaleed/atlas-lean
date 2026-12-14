/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedBlockRejectionSamplingComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Probability.CappedBlockRejectionSamplingComplete`

Positive nonzero tests for both clauses of `totalVariationDist_cappedBlockRejection_le` on
`Fin 3` ($k = 2$, $T = 2$), plus a genuine negative boundary test on `Bool` ($k = 2$, $A = \top$,
$T = 1$) where `f : A → Bool` is surjective and all hypotheses except the fiber-size condition
`hfib` hold, yet the total variation bound `(1 - |A| / 2^k)^T = 0` fails because the output law
places mass $1/4$ on `false` while $\mu(\{\mathrm{false}\}) = 1/2$.
-/

open MeasureTheory
open MathlibExt.Probability
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

namespace MathlibExtTest.Probability.CappedBlockRejectionSamplingComplete

/-- Positive nonzero test for the second clause of `totalVariationDist_cappedBlockRejection_le`
at `m = 3`, `d = 0`, `T = 2`: the bound `(1 / 2) ^ 2 = 1 / 4` is strictly positive and holds. -/
example :
    (0 : ℝ) < (1 / 2 : ℝ) ^ 2 ∧
      totalVariationDist (firstSuccessLaw (uniformBlockAttempt 3) (0 : Fin 3) 2)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) ≤ (1 / 2 : ℝ) ^ 2 :=
  ⟨by norm_num, totalVariationDist_cappedBlockRejection_le.{0}.2 3 (by decide) 0 2⟩

/-- Positive nonzero test for the first clause of `totalVariationDist_cappedBlockRejection_le`
on `S = Bool`, `k = 2`, `A = {false×false, true×true}` (`|A| = 2`), `μ = uniformOn Set.univ`,
`T = 2`: the bound `(1 - 2 / 4)^2 = 1 / 4` is strictly positive and holds. -/
example :
    let A : Finset (Fin 2 → Bool) := {fun _ => false, fun _ => true}
    let f : A → Bool := fun b => b.1 0
    (0 : ℝ) < (1 - (A.card : ℝ) / (2 : ℝ) ^ 2) ^ 2 ∧
      totalVariationDist (firstSuccessLaw (blockRejectionAttempt 2 A f) false 2)
        (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) ≤
        (1 - (A.card : ℝ) / (2 : ℝ) ^ 2) ^ 2 := by
  intro A f
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have hne : (fun _ : Fin 2 => false) ≠ (fun _ : Fin 2 => true) := fun h =>
    Bool.noConfusion (congrFun h 0)
  have hAcard : A.card = 2 := Finset.card_pair hne
  have hf_surj : Function.Surjective f := by
    intro s
    cases s
    · exact ⟨⟨fun _ => false, by simp [A]⟩, rfl⟩
    · exact ⟨⟨fun _ => true, by simp [A]⟩, rfl⟩
  have hfib : ∀ s : Bool, (Nat.card {b : A // f b = s} : ℝ) =
      (A.card : ℝ) * (ProbabilityTheory.uniformOn (Set.univ : Set Bool) {s}).toReal := by
    intro s
    have hcard1 : Nat.card {b : A // f b = s} = 1 := by
      cases s
      · have : Unique {b : A // f b = false} :=
          { default := ⟨⟨fun _ => false, by simp [A]⟩, rfl⟩
            uniq := fun ⟨⟨b, hb⟩, hfb⟩ => by
              simp only [A, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · rfl
              · simp [f] at hfb }
        exact Nat.card_unique
      · have : Unique {b : A // f b = true} :=
          { default := ⟨⟨fun _ => true, by simp [A]⟩, rfl⟩
            uniq := fun ⟨⟨b, hb⟩, hfb⟩ => by
              simp only [A, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · simp [f] at hfb
              · rfl }
        exact Nat.card_unique
    have hunif : (ProbabilityTheory.uniformOn (Set.univ : Set Bool) {s}).toReal = 1 / 2 := by
      rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
        Set.univ_inter, Measure.count_apply_finite _ (Set.toFinite _),
        Measure.count_apply_finite _ (Set.toFinite _)]
      simp [ENNReal.toReal_inv]
    rw [hcard1, hAcard, hunif]
    norm_num
  refine ⟨by rw [hAcard]; norm_num,
    totalVariationDist_cappedBlockRejection_le.1 Bool _ 2 A f hf_surj hfib false 2⟩

/-- Genuine negative boundary test: take `S = Bool`, `μ = uniformOn Set.univ`, `k = 2`,
`A = Finset.univ` (`|A| = 4`), `T = 1`, and `f : A → Bool` mapping only `(false, false)` to
`false` and the other 3 blocks to `true`. Then `f` is surjective and all hypotheses except `hfib`
hold, yet `totalVariationDist > 0 = (1 - |A| / 2^k)^1`, so the stated bound fails. -/
example :
    let A : Finset (Fin 2 → Bool) := Finset.univ
    let f : A → Bool := fun b => decide (b.1 ≠ fun _ => false)
    let μ : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
    Function.Surjective f ∧
      ¬ (∀ s : Bool, (Nat.card {b : A // f b = s} : ℝ) = (A.card : ℝ) * (μ {s}).toReal) ∧
      ¬ (totalVariationDist (firstSuccessLaw (blockRejectionAttempt 2 A f) false 1) μ ≤
        (1 - (A.card : ℝ) / (2 : ℝ) ^ 2) ^ 1) := by
  intro A f μ
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have hAcard : A.card = 4 := by simp [A]
  have hμ_false : μ {false} = (2 : ℝ≥0∞)⁻¹ := by
    rw [show μ = ProbabilityTheory.uniformOn (Set.univ : Set Bool) from rfl,
      ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
      Set.univ_inter, Measure.count_apply_finite _ (Set.toFinite _),
      Measure.count_apply_finite _ (Set.toFinite _)]
    simp
  have hcard_false : Nat.card {b : A // f b = false} = 1 := by
    have : Unique {b : A // f b = false} :=
      { default := ⟨⟨fun _ => false, Finset.mem_univ _⟩, by simp [f]⟩
        uniq := fun ⟨⟨b, _⟩, hfb⟩ => by
          simp only [f, decide_eq_false_iff_not, not_not] at hfb
          exact Subtype.ext (Subtype.ext hfb) }
    exact Nat.card_unique
  refine ⟨?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨⟨fun _ => false, Finset.mem_univ _⟩, by simp [f]⟩
    · refine ⟨⟨fun _ => true, Finset.mem_univ _⟩, ?_⟩
      simp only [f, decide_eq_true_eq]
      intro h
      exact Bool.noConfusion (congrFun h 0)
  · intro hfib
    have h0 := hfib false
    rw [hcard_false, hAcard, hμ_false] at h0
    simp [ENNReal.toReal_inv] at h0
    norm_num at h0
  · intro hle
    have hrhs : (1 - (A.card : ℝ) / (2 : ℝ) ^ 2) ^ 1 = 0 := by
      rw [hAcard]
      norm_num
    rw [hrhs] at hle
    have hsing_inl : MeasurableSet ({Sum.inl ()} : Set (Unit ⊕ Bool)) := by
      rw [← Set.image_singleton]
      exact (MeasurableSet.singleton ()).inl_image
    have hsing_inr : MeasurableSet ({Sum.inr false} : Set (Unit ⊕ Bool)) := by
      rw [← Set.image_singleton]
      exact (MeasurableSet.singleton false).inr_image
    have hfail0 : blockRejectionAttempt 2 A f {Sum.inl ()} = 0 := by
      rw [blockRejectionAttempt, Measure.map_apply (measurable_of_countable _) hsing_inl]
      have hpre : (fun b : Fin 2 → Bool =>
          if h : b ∈ A then Sum.inr (f ⟨b, h⟩) else Sum.inl ()) ⁻¹' {Sum.inl ()} = ∅ := by
        ext b
        simp [A]
      rw [hpre, measure_empty]
    have h1 : firstSuccessLaw (blockRejectionAttempt 2 A f) false 1 {false} = (4 : ℝ≥0∞)⁻¹ := by
      simp only [firstSuccessLaw, hfail0, zero_smul, add_zero]
      rw [Measure.comap_apply _ Sum.inr_injective (fun _ hs => hs.inr_image) _
          (MeasurableSet.singleton false),
        Set.image_singleton, blockRejectionAttempt,
        Measure.map_apply (measurable_of_countable _) hsing_inr]
      have hpre : (fun b : Fin 2 → Bool =>
          if h : b ∈ A then Sum.inr (f ⟨b, h⟩) else Sum.inl ()) ⁻¹' {Sum.inr false} =
          {fun _ => false} := by
        ext b
        simp [A, f]
      rw [hpre, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
        Set.univ_inter, Measure.count_apply_finite _ (Set.toFinite _),
        Measure.count_apply_finite _ (Set.toFinite _)]
      simp
    have hprob_att : IsProbabilityMeasure (blockRejectionAttempt 2 A f) := by
      have : IsProbabilityMeasure
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Bool))) :=
        ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
      exact ⟨by
        rw [blockRejectionAttempt, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
    have htv0 : totalVariationDist (firstSuccessLaw (blockRejectionAttempt 2 A f) false 1) μ = 0 :=
      le_antisymm hle totalVariationDist_nonneg
    have hmeas_eq : firstSuccessLaw (blockRejectionAttempt 2 A f) false 1 = μ :=
      totalVariationDist_eq_zero_iff.mp htv0
    have heq : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← h1, ← hμ_false, hmeas_eq]
    have heq' := congrArg ENNReal.toReal heq
    simp [ENNReal.toReal_inv] at heq'

end MathlibExtTest.Probability.CappedBlockRejectionSamplingComplete
