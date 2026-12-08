/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Diagnostics.BinaryObservation
public import MathlibExt.Probability.Causality.Standardization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace WantedExt.Biology.MisclassifiedExposureWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality
open MathlibExt.Biology.Diagnostics.BinaryObservation

private lemma preimage_bool_compl {Ω : Type*} (f : Ω → Bool) :
    (f ⁻¹' {true})ᶜ = f ⁻¹' {false} := by
  ext ω
  cases h : f ω <;> simp

private lemma preimage_bool_disjoint {Ω : Type*} (f : Ω → Bool) :
    Disjoint (f ⁻¹' {true}) (f ⁻¹' {false}) := by
  rw [← preimage_bool_compl f]
  exact disjoint_compl_right

private lemma preimage_bool_union {Ω : Type*} (f : Ω → Bool) :
    (f ⁻¹' {true}) ∪ (f ⁻¹' {false}) = Set.univ := by
  rw [← preimage_bool_compl f]
  exact Set.union_compl_self _

set_option linter.unusedVariables false in
/-- Nondifferential recording of a binary exposure changes its mean-difference coefficient by
`βStar / β = p + n - 1` when `β ≠ 0`. The conditional means `m` and `mStar` are expectations
under the corresponding conditional measures; their differences are the exposure coefficients
in single-binary-covariate linear regressions with intercept.

Here `π`, `se`, and `sp` are prevalence, sensitivity, and specificity from the joint law of
`E` and `EStar`. Bayes' formula gives the predictive probabilities
`p = P(E = true | EStar = true) = ppv (π, se, sp)` and
`n = P(E = false | EStar = false) = ppv (1 - π, sp, se)`.
Both values of each binary variable have positive probability. The measurable random-variable
hypotheses make the conditioning events and outcome events measurable, as required by
`CondIndepDiscrete` and the finite-stratum integration prerequisites.

Source: ATLAS, "How a misclassified binary exposure changes a mean difference",
https://github.com/facebookresearch/atlas-lean. -/
public theorem meanDifference_ratio_eq_ppv_add_npv_sub_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E EStar : Ω → Bool) (Y : Ω → ℝ)
    (hE : Measurable E) (hEStar : Measurable EStar)
    (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hEStarpos : ∀ j : Bool, 0 < μ.real (EStar ⁻¹' {j}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E) :
    let m := fun e : Bool => ∫ ω, Y ω ∂μ[|E ⁻¹' {e}]
    let mStar := fun j : Bool => ∫ ω, Y ω ∂μ[|EStar ⁻¹' {j}]
    let β := m true - m false
    let βStar := mStar true - mStar false
    let π := μ.real (E ⁻¹' {true})
    let se := propensity μ (EStar ⁻¹' {true}) E true
    let sp := propensity μ (EStar ⁻¹' {false}) E false
    let p := ppv (π, se, sp)
    let n := ppv (1 - π, sp, se)
    ∀ (hβ : β ≠ 0), βStar / β = p + n - 1 := by
  intro m mStar β βStar π se sp p n hβ
  set T : Set Ω := EStar ⁻¹' {true}
  set F : Set Ω := EStar ⁻¹' {false}
  set A₁ : Set Ω := E ⁻¹' {true}
  set A₀ : Set Ω := E ⁻¹' {false}
  have hTm : MeasurableSet T := hEStar (measurableSet_singleton true)
  have hFm : MeasurableSet F := hEStar (measurableSet_singleton false)
  have hA₁m : MeasurableSet A₁ := hE (measurableSet_singleton true)
  have hA₀m : MeasurableSet A₀ := hE (measurableSet_singleton false)
  have hTF_disj : Disjoint T F := preimage_bool_disjoint EStar
  have hTF_union : T ∪ F = Set.univ := preimage_bool_union EStar
  have hA_disj : Disjoint A₁ A₀ := preimage_bool_disjoint E
  have hA_union : A₁ ∪ A₀ = Set.univ := preimage_bool_union E
  have hπ_pos : 0 < π := hEpos true
  have hA₀_pos : 0 < μ.real A₀ := hEpos false
  have hT_pos : 0 < μ.real T := hEStarpos true
  have hF_pos : 0 < μ.real F := hEStarpos false
  have hA₀_eq : μ.real A₀ = 1 - π := by
    have hsum : π + μ.real A₀ = 1 := by
      rw [← measureReal_union hA_disj hA₀m, hA_union, probReal_univ]
    linarith
  have hTA₁ : μ.real (T ∩ A₁) = π * se := by
    have := measureReal_inter_preimage_eq_propensity_mul (μ := μ) (T := T) (X := E) true
    linarith
  have hFA₀ : μ.real (F ∩ A₀) = (1 - π) * sp := by
    have := measureReal_inter_preimage_eq_propensity_mul (μ := μ) (T := F) (X := E) false
    rw [hA₀_eq] at this
    linarith
  have hTA₀ : μ.real (T ∩ A₀) = (1 - π) * (1 - sp) := by
    have hunion : (T ∩ A₀) ∪ (F ∩ A₀) = A₀ := by
      rw [← Set.union_inter_distrib_right, hTF_union, Set.univ_inter]
    have hdisj : Disjoint (T ∩ A₀) (F ∩ A₀) := hTF_disj.mono Set.inter_subset_left
      Set.inter_subset_left
    have hsum : μ.real (T ∩ A₀) + μ.real (F ∩ A₀) = μ.real A₀ := by
      rw [← measureReal_union hdisj (hFm.inter hA₀m), hunion]
    linarith
  have hFA₁ : μ.real (F ∩ A₁) = π * (1 - se) := by
    have hunion : (T ∩ A₁) ∪ (F ∩ A₁) = A₁ := by
      rw [← Set.union_inter_distrib_right, hTF_union, Set.univ_inter]
    have hdisj : Disjoint (T ∩ A₁) (F ∩ A₁) := hTF_disj.mono Set.inter_subset_left
      Set.inter_subset_left
    have hsum : μ.real (T ∩ A₁) + μ.real (F ∩ A₁) = π := by
      rw [← measureReal_union hdisj (hFm.inter hA₁m), hunion]
    linarith
  have hT_eq : μ.real T = π * se + (1 - π) * (1 - sp) := by
    have hunion : (T ∩ A₁) ∪ (T ∩ A₀) = T := by
      rw [← Set.inter_union_distrib_left, hA_union, Set.inter_univ]
    have hdisj : Disjoint (T ∩ A₁) (T ∩ A₀) := hA_disj.mono Set.inter_subset_right
      Set.inter_subset_right
    rw [← hunion, measureReal_union hdisj (hTm.inter hA₀m), hTA₁, hTA₀]
  have hF_eq : μ.real F = (1 - π) * sp + π * (1 - se) := by
    have hunion : (F ∩ A₁) ∪ (F ∩ A₀) = F := by
      rw [← Set.inter_union_distrib_left, hA_union, Set.inter_univ]
    have hdisj : Disjoint (F ∩ A₁) (F ∩ A₀) := hA_disj.mono Set.inter_subset_right
      Set.inter_subset_right
    rw [← hunion, measureReal_union hdisj (hFm.inter hA₀m), hFA₁, hFA₀]
    ring
  have hp_eq : p = π * se / μ.real T := by
    simp only [p, ppv, hT_eq]
  have hn_eq : n = (1 - π) * sp / μ.real F := by
    have hden : (1 - π) * sp + (1 - (1 - π)) * (1 - se) = μ.real F := by
      rw [hF_eq]; ring
    simp only [n, ppv, hden]
  have hprop_T_false : propensity μ T E false = 1 - sp := by
    rw [propensity, hTA₀, hA₀_eq]
    have h1π : 1 - π ≠ 0 := by linarith
    field_simp [h1π]
  have hint_A₁ : ∫ ω in A₁, Y ω ∂μ = π * m true := by
    change ∫ ω in A₁, Y ω ∂μ = π * ∫ ω, Y ω ∂μ[|A₁]
    rw [integral_cond_eq_inv_mul]
    change ∫ ω in A₁, Y ω ∂μ = π * (π⁻¹ * ∫ ω in A₁, Y ω ∂μ)
    field_simp [hπ_pos.ne']
  have hint_A₀ : ∫ ω in A₀, Y ω ∂μ = (1 - π) * m false := by
    change ∫ ω in A₀, Y ω ∂μ = (1 - π) * ∫ ω, Y ω ∂μ[|A₀]
    rw [integral_cond_eq_inv_mul, hA₀_eq]
    have h1π : 1 - π ≠ 0 := by linarith
    field_simp [h1π]
  have hint_TA₁ : ∫ ω in T ∩ A₁, Y ω ∂μ = π * se * m true := by
    rw [setIntegral_inter_eq_propensity_mul hY hnd true, hint_A₁]
    ring
  have hint_TA₀ : ∫ ω in T ∩ A₀, Y ω ∂μ = (1 - π) * (1 - sp) * m false := by
    rw [setIntegral_inter_eq_propensity_mul hY hnd false, hprop_T_false, hint_A₀]
    ring
  have hint_FA₁ : ∫ ω in F ∩ A₁, Y ω ∂μ = π * (1 - se) * m true := by
    have hunion : (T ∩ A₁) ∪ (F ∩ A₁) = A₁ := by
      rw [← Set.union_inter_distrib_right, hTF_union, Set.univ_inter]
    have hdisj : Disjoint (T ∩ A₁) (F ∩ A₁) := hTF_disj.mono Set.inter_subset_left
      Set.inter_subset_left
    have hsum : (∫ ω in T ∩ A₁, Y ω ∂μ) + (∫ ω in F ∩ A₁, Y ω ∂μ) = ∫ ω in A₁, Y ω ∂μ := by
      rw [← setIntegral_union hdisj (hFm.inter hA₁m) hYi.integrableOn hYi.integrableOn, hunion]
    rw [hint_TA₁, hint_A₁] at hsum
    linarith
  have hint_FA₀ : ∫ ω in F ∩ A₀, Y ω ∂μ = (1 - π) * sp * m false := by
    have hunion : (T ∩ A₀) ∪ (F ∩ A₀) = A₀ := by
      rw [← Set.union_inter_distrib_right, hTF_union, Set.univ_inter]
    have hdisj : Disjoint (T ∩ A₀) (F ∩ A₀) := hTF_disj.mono Set.inter_subset_left
      Set.inter_subset_left
    have hsum : (∫ ω in T ∩ A₀, Y ω ∂μ) + (∫ ω in F ∩ A₀, Y ω ∂μ) = ∫ ω in A₀, Y ω ∂μ := by
      rw [← setIntegral_union hdisj (hFm.inter hA₀m) hYi.integrableOn hYi.integrableOn, hunion]
    rw [hint_TA₀, hint_A₀] at hsum
    linarith
  have hmStar_true : mStar true = p * m true + (1 - p) * m false := by
    have hunion : (T ∩ A₁) ∪ (T ∩ A₀) = T := by
      rw [← Set.inter_union_distrib_left, hA_union, Set.inter_univ]
    have hdisj : Disjoint (T ∩ A₁) (T ∩ A₀) := hA_disj.mono Set.inter_subset_right
      Set.inter_subset_right
    have hint_T : ∫ ω in T, Y ω ∂μ = π * se * m true + (1 - π) * (1 - sp) * m false := by
      rw [← hunion, setIntegral_union hdisj (hTm.inter hA₀m) hYi.integrableOn hYi.integrableOn,
        hint_TA₁, hint_TA₀]
    change ∫ ω, Y ω ∂μ[|T] = p * m true + (1 - p) * m false
    have hTne : μ.real T ≠ 0 := hT_pos.ne'
    have h1p : 1 - p = (1 - π) * (1 - sp) / μ.real T := by
      rw [hp_eq, one_sub_div hTne, hT_eq]
      ring
    rw [integral_cond_eq_inv_mul, hint_T, h1p, hp_eq]
    ring
  have hmStar_false : mStar false = (1 - n) * m true + n * m false := by
    have hunion : (F ∩ A₁) ∪ (F ∩ A₀) = F := by
      rw [← Set.inter_union_distrib_left, hA_union, Set.inter_univ]
    have hdisj : Disjoint (F ∩ A₁) (F ∩ A₀) := hA_disj.mono Set.inter_subset_right
      Set.inter_subset_right
    have hint_F : ∫ ω in F, Y ω ∂μ = π * (1 - se) * m true + (1 - π) * sp * m false := by
      rw [← hunion, setIntegral_union hdisj (hFm.inter hA₀m) hYi.integrableOn hYi.integrableOn,
        hint_FA₁, hint_FA₀]
    change ∫ ω, Y ω ∂μ[|F] = (1 - n) * m true + n * m false
    have hFne : μ.real F ≠ 0 := hF_pos.ne'
    have h1n : 1 - n = π * (1 - se) / μ.real F := by
      rw [hn_eq, one_sub_div hFne, hF_eq]
      ring
    rw [integral_cond_eq_inv_mul, hint_F, h1n, hn_eq]
    ring
  have hβStar : βStar = (p + n - 1) * β := by
    simp only [βStar, β, hmStar_true, hmStar_false]
    ring
  rw [hβStar, mul_div_cancel_right₀ _ hβ]

end WantedExt.Biology.MisclassifiedExposureWanted
