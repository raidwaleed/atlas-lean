/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DelayedHIVEducationComplete
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Tests for `Domains.Biology.Epidemiology.DelayedHIVEducationComplete`

Focused nonzero positive tests for all three public theorems (`nonneg_of_inPhaseSet`,
`permanence`, `endemic_isLinearlyStable_of_u_eq_zero`) plus genuinely checked negative
boundary tests showing why the positive-infection and supercritical threshold hypotheses
cannot be dropped.
-/

open Filter Set Topology
open Domains.Biology.Epidemiology.DelayedHIVEducation
open WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted

namespace DomainsTest.Biology.Epidemiology.DelayedHIVEducationComplete

/-- Concrete admissible supercritical parameter set with `u = 0`, `D₀ = 1 < 3 = β₀`,
`β₁, β₂ ≤ β₀`, and `(q / η) (β₁ γ₁ + β₂ γ₂) = 2 ≤ 4 = D₀ (D₀ + (q / η) γ)`. -/
private def pPos : Params where
  B := 2
  μ := 1
  d := 1
  q := 1
  η := 1
  γ₀ := 1
  γ₁ := 1
  γ₂ := 1
  β₀ := 3
  β₁ := 1
  β₂ := 1
  u := 0

private lemma pPos_adm : pPos.Admissible :=
  ⟨by norm_num [pPos], by norm_num [pPos], by norm_num [pPos], by norm_num [pPos],
   by norm_num [pPos], by norm_num [pPos], by norm_num [pPos], by norm_num [pPos],
   by norm_num [pPos], by norm_num [pPos], by norm_num [pPos], by norm_num [pPos]⟩

private lemma pPos_D₀_lt_β₀ : pPos.D₀ < pPos.β₀ := by
  norm_num [Params.D₀, pPos]

private lemma pPos_endemic_inPhaseSet {i : ℝ} (hi : 0 < i)
    (heq : pPos.IsEquilibrium (pPos.eqS₀ i) (pPos.eqS₁ i) (pPos.eqS₂ i) (pPos.eqZ i) i) :
    pPos.InPhaseSet (pPos.eqS₀ i) (pPos.eqS₁ i) (pPos.eqS₂ i) (pPos.eqZ i) (fun _ => i) := by
  have hden : 0 < pPos.μ + pPos.b₀ * i := pPos.denom_pos pPos_adm hi.le
  have hs0 : 0 ≤ pPos.eqS₀ i := by
    unfold Params.eqS₀; exact div_nonneg pPos_adm.B_pos.le hden.le
  have hs1 : 0 ≤ pPos.eqS₁ i := by
    unfold Params.eqS₁
    have := pPos_adm.B_pos; have := pPos_adm.q_pos; have := pPos_adm.η_pos
    have := pPos_adm.γ₁_pos; have := pPos_adm.μ_pos; have := pPos_adm.β₁_pos
    have := pPos.b₀_pos pPos_adm; positivity
  have hs2 : 0 ≤ pPos.eqS₂ i := by
    unfold Params.eqS₂
    have := pPos_adm.B_pos; have := pPos_adm.q_pos; have := pPos_adm.η_pos
    have := pPos_adm.γ₂_pos; have := pPos_adm.μ_pos; have := pPos_adm.β₂_pos
    have := pPos.b₀_pos pPos_adm; positivity
  have hz : 0 ≤ pPos.eqZ i := by
    unfold Params.eqZ
    have := pPos_adm.q_pos; have := pPos_adm.η_pos; positivity
  obtain ⟨h0, h1, h2, h3, h4⟩ := heq
  have hsum : pPos.eqS₀ i + pPos.eqS₁ i + pPos.eqS₂ i + i ≤ pPos.B / pPos.μ := by
    have hγ₀ : 0 ≤ pPos.γ₀ * pPos.eqZ i * pPos.eqS₀ i :=
      mul_nonneg (mul_nonneg pPos_adm.γ₀_pos.le hz) hs0
    have hdi : 0 ≤ pPos.d * i := mul_nonneg pPos_adm.d_pos.le hi.le
    change (2 : ℝ) - (1 + 1 + 1) * pPos.eqS₀ i * pPos.eqZ i - 3 * pPos.eqS₀ i * i -
      1 * pPos.eqS₀ i = 0 at h0
    change (1 : ℝ) * pPos.eqS₀ i * pPos.eqZ i - 1 * pPos.eqS₁ i * i - 1 * pPos.eqS₁ i = 0 at h1
    change (1 : ℝ) * pPos.eqS₀ i * pPos.eqZ i - 1 * pPos.eqS₂ i * i - 1 * pPos.eqS₂ i = 0 at h2
    change (3 : ℝ) * pPos.eqS₀ i * i + 1 * pPos.eqS₁ i * i + 1 * pPos.eqS₂ i * i -
      1 * i - 1 * i = 0 at h4
    change (0 : ℝ) ≤ 1 * pPos.eqZ i * pPos.eqS₀ i at hγ₀
    change (0 : ℝ) ≤ 1 * i at hdi
    change pPos.eqS₀ i + pPos.eqS₁ i + pPos.eqS₂ i + i ≤ 2 / 1
    linarith
  have hzle : pPos.eqZ i ≤ pPos.q * pPos.B / (pPos.μ * pPos.η) := by
    change (1 : ℝ) * i - 1 * pPos.eqZ i = 0 at h3
    change pPos.eqS₀ i + pPos.eqS₁ i + pPos.eqS₂ i + i ≤ 2 / 1 at hsum
    change pPos.eqZ i ≤ 1 * 2 / (1 * 1)
    linarith
  exact ⟨hs0, hs1, hs2, hz, fun _ _ => hi.le, hsum, hzle⟩

/-- Positive nonzero test for `nonneg_of_inPhaseSet` at the unique endemic equilibrium of `pPos`. -/
theorem test_nonneg_of_inPhaseSet_endemic :
    ∃ i > 0, ∀ t : ℝ, 0 ≤ t →
      0 ≤ pPos.eqS₀ i ∧ 0 ≤ pPos.eqS₁ i ∧ 0 ≤ pPos.eqS₂ i ∧ 0 ≤ pPos.eqZ i ∧ 0 ≤ i := by
  obtain ⟨i, hi, _, heq, _⟩ := pPos.existsUnique_endemicEquilibrium pPos_adm pPos_D₀_lt_β₀
  have hsol := (pPos.isSolution_const_iff (pPos.eqS₀ i) (pPos.eqS₁ i)
    (pPos.eqS₂ i) (pPos.eqZ i) i).2 heq
  have hphase := pPos_endemic_inPhaseSet hi heq
  exact ⟨i, hi, nonneg_of_inPhaseSet pPos pPos_adm hsol hphase⟩

/-- Positive nonzero test for `permanence` applied to `pPos` and its endemic equilibrium. -/
theorem test_permanence_endemic :
    ∃ m > 0, ∃ i > 0,
      (∀ᶠ _t : ℝ in atTop, m ≤ i) ∧
      ∀ δ > 0, ∃ᶠ _t : ℝ in atTop,
        pPos.μ * (pPos.β₀ - pPos.D₀) /
          (pPos.D₀ * (pPos.β₀ + pPos.q / pPos.η * pPos.γ)) - δ ≤ i := by
  obtain ⟨m, hm, hperm⟩ := permanence pPos pPos_adm
    (by norm_num [pPos]) (by norm_num [pPos]) pPos_D₀_lt_β₀
  obtain ⟨i, hi, _, heq, _⟩ := pPos.existsUnique_endemicEquilibrium pPos_adm pPos_D₀_lt_β₀
  have hsol := (pPos.isSolution_const_iff (pPos.eqS₀ i) (pPos.eqS₁ i)
    (pPos.eqS₂ i) (pPos.eqZ i) i).2 heq
  have hphase := pPos_endemic_inPhaseSet hi heq
  have hs0_pos : 0 < pPos.eqS₀ i := by
    unfold Params.eqS₀
    exact div_pos pPos_adm.B_pos (pPos.denom_pos pPos_adm hi.le)
  obtain ⟨hlo, hlim⟩ := hperm _ _ _ _ _ hsol hphase hs0_pos (fun _ _ => hi)
  exact ⟨m, hm, i, hi, hlo, hlim⟩

/-- Positive nonzero test for `endemic_isLinearlyStable_of_u_eq_zero` on `pPos`. -/
theorem test_endemic_isLinearlyStable_of_u_eq_zero :
    ∃ β₀ : ℝ, pPos.D₀ < β₀ ∧
      let p' : Params := { pPos with β₀ := β₀ }
      ∀ s₀ s₁ s₂ z i, p'.IsEquilibrium s₀ s₁ s₂ z i → 0 < i →
        p'.IsLinearlyStable s₀ s₁ s₂ z i := by
  have hcond : pPos.q / pPos.η * (pPos.β₁ * pPos.γ₁ + pPos.β₂ * pPos.γ₂) ≤
      pPos.D₀ * (pPos.D₀ + pPos.q / pPos.η * pPos.γ) := by
    norm_num [Params.D₀, Params.γ, pPos]
  obtain ⟨βmax, hβmax, hstab, _⟩ :=
    endemic_isLinearlyStable_of_u_eq_zero pPos pPos_adm rfl hcond
  cases βmax with
  | top =>
    refine ⟨pPos.D₀ + 1, by linarith, ?_⟩
    exact hstab (pPos.D₀ + 1) (by linarith) (WithTop.coe_lt_top _)
  | coe b =>
    have hb : pPos.D₀ < b := WithTop.coe_lt_coe.mp hβmax
    refine ⟨(pPos.D₀ + b) / 2, by linarith, ?_⟩
    exact hstab ((pPos.D₀ + b) / 2) (by linarith) (WithTop.coe_lt_coe.mpr (by linarith))

/-- Negative boundary test 1: dropping `0 < I θ` on `[-u, 0]` breaks permanence even when
`D₀ < β₀`, `InPhaseSet`, and `0 < S₀ 0` all hold (witnessed by the disease-free solution). -/
theorem test_permanence_requires_positive_I :
    pPos.IsSolution (fun _ => pPos.B / pPos.μ) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) ∧
    pPos.InPhaseSet (pPos.B / pPos.μ) 0 0 0 (fun _ => 0) ∧
    0 < pPos.B / pPos.μ ∧
    ¬ ∃ m > (0 : ℝ), ∀ᶠ _t : ℝ in atTop, m ≤ (0 : ℝ) := by
  refine ⟨(pPos.isSolution_const_iff _ _ _ _ _).2 (pPos.isEquilibrium_diseaseFree pPos_adm),
    ?_, div_pos pPos_adm.B_pos pPos_adm.μ_pos, ?_⟩
  · refine ⟨div_nonneg pPos_adm.B_pos.le pPos_adm.μ_pos.le, le_rfl, le_rfl, le_rfl,
      fun _ _ => le_rfl, by linarith, by norm_num [pPos]⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨t, ht⟩ := h.exists
    linarith

/-- Negative boundary test 2: dropping `D₀ < β₀` breaks permanence even when `β₁, β₂ ≤ β₀`
and `I` stays nonnegative — for `β₀ = 1/2 < 1 = D₀`, every solution in `𝒳_u` satisfies
`I(t) → 0`, ruling out any positive eventual lower bound. -/
theorem test_permanence_requires_supercritical :
    let pSub : Params := { pPos with β₀ := 1 / 2, β₁ := 1 / 4, β₂ := 1 / 4 }
    pSub.Admissible ∧ pSub.β₀ < pSub.D₀ ∧
    ∀ {S₀ S₁ S₂ Z I : ℝ → ℝ}, pSub.IsSolution S₀ S₁ S₂ Z I →
      pSub.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I →
      ¬ ∃ m > (0 : ℝ), ∀ᶠ t : ℝ in atTop, m ≤ I t := by
  intro pSub
  have hSub_adm : pSub.Admissible :=
    ⟨by norm_num [pSub, pPos], by norm_num [pSub, pPos], by norm_num [pSub, pPos],
     by norm_num [pSub, pPos], by norm_num [pSub, pPos], by norm_num [pSub, pPos],
     by norm_num [pSub, pPos], by norm_num [pSub, pPos], by norm_num [pSub, pPos],
     by norm_num [pSub, pPos], by norm_num [pSub, pPos], by norm_num [pSub, pPos]⟩
  have hSub_lt : pSub.β₀ < pSub.D₀ := by norm_num [Params.D₀, pSub, pPos]
  refine ⟨hSub_adm, hSub_lt, ?_⟩
  intro S₀ S₁ S₂ Z I hsol hphase ⟨m, hm, hlo⟩
  have hnonneg : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t :=
    nonneg_of_inPhaseSet pSub hSub_adm hsol hphase
  have htend : Tendsto I atTop (𝓝 0) :=
    (hsol.tendsto_diseaseFree hSub_adm hnonneg hphase hSub_lt.le
      (by norm_num [Params.D₀, pSub, pPos]) (by norm_num [Params.D₀, pSub, pPos])).2.2.2.2
  have hlt : ∀ᶠ t in atTop, I t < m := htend.eventually (Iio_mem_nhds hm)
  obtain ⟨t, ht1, ht2⟩ := (hlo.and hlt).exists
  linarith

end DomainsTest.Biology.Epidemiology.DelayedHIVEducationComplete
