/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Separations.RachfordRiceBalance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators
open Set

namespace WantedExt.Chemistry

private lemma denom_pos_on_Icc {K β : ℝ} (hK : 0 < K) (hβ : β ∈ Icc (0 : ℝ) 1) :
    0 < 1 + β * (K - 1) := by
  have hrew : 1 + β * (K - 1) = (1 - β) + β * K := by ring
  rw [hrew]
  rcases eq_or_lt_of_le hβ.1 with rfl | hpos
  · linarith
  · have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
    have h2 : 0 < β * K := mul_pos hpos hK
    linarith

private lemma hasDerivAt_term {z K β : ℝ} (hK : 0 < K) (hβ : β ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => z * (K - 1) / (1 + t * (K - 1)))
      (-(z * (K - 1) ^ 2 / (1 + β * (K - 1)) ^ 2)) β := by
  have hden : 1 + β * (K - 1) ≠ 0 := (denom_pos_on_Icc hK hβ).ne'
  have hd_den : HasDerivAt (fun t : ℝ => 1 + t * (K - 1)) (K - 1) β := by
    have h1 : HasDerivAt (fun t : ℝ => t * (K - 1)) (K - 1) β := by
      simpa only [one_mul] using (hasDerivAt_id' β).mul_const (K - 1)
    exact h1.const_add (1 : ℝ)
  have hd := (hasDerivAt_const β (z * (K - 1))).div hd_den hden
  convert hd using 1
  ring

/-- For finitely many components in the flash-balance setting, let the feed composition `z`
be nonnegative and normalized and the equilibrium ratios `K` be positive. The Rachford–Rice
function `g` has the displayed derivative on `[0, 1]` and the stated endpoint values.
If a positive-feed component has `K ≠ 1`, its derivative is negative and `g` is strictly
decreasing. An interior root exists exactly when `g 0 > 0` and `g 1 < 0`, equivalently when
both `∑ i, z i * K i > 1` and `∑ i, z i / K i > 1`; any root in `[0, 1]` is unique.
The endpoints are roots exactly when their respective sums equal one. If every positive-feed
component has `K = 1`, `g` vanishes for every real argument (using Lean's total real division),
so every vapour fraction in `[0, 1]` is a root.

Source: M. Adewumi, *Phase Relations in Reservoir Engineering*, LibreTexts, §13.2,
[Objective Function and Newton–Raphson Procedure](https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Phase_Relations_in_Reservoir_Engineering_(Adewumi)/13%3A_Elementary_Vapor-Liquid_Equilibrium_II/13.02%3A_Objective_Function_and_Newton-Raphson_Procedure).
Adewumi §13.2 gives the objective and its Newton update. The source does not prove the
monotonicity, endpoint and uniqueness criteria, or the all-real degenerate case stated here. -/
public theorem rachford_rice_monotonicity {ι : Type*} [Fintype ι]
    (z K : ι → ℝ) (hz₀ : ∀ i, 0 ≤ z i) (hz : ∑ i, z i = 1)
    (hK : ∀ i, 0 < K i) :
    let g : ℝ → ℝ := fun β => ∑ i, z i * (K i - 1) / (1 + β * (K i - 1))
    let dg : ℝ → ℝ := fun β =>
      -(∑ i, z i * (K i - 1) ^ 2 / (1 + β * (K i - 1)) ^ 2)
    g 0 = (∑ i, z i * K i) - 1 ∧
    g 1 = 1 - ∑ i, z i / K i ∧
    (∀ β ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg β) β) ∧
    ((∃ i, 0 < z i ∧ K i ≠ 1) →
      StrictAntiOn g (Icc (0 : ℝ) 1) ∧
      (∀ β ∈ Icc (0 : ℝ) 1, dg β < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔ 0 < g 0 ∧ g 1 < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔
        1 < ∑ i, z i * K i ∧ 1 < ∑ i, z i / K i) ∧
      (∀ β₁ ∈ Icc (0 : ℝ) 1, ∀ β₂ ∈ Icc (0 : ℝ) 1,
        g β₁ = 0 → g β₂ = 0 → β₁ = β₂)) ∧
    (g 0 = 0 ↔ ∑ i, z i * K i = 1) ∧
    (g 1 = 0 ↔ ∑ i, z i / K i = 1) ∧
    ((∀ i, 0 < z i → K i = 1) → ∀ β : ℝ, g β = 0) := by
  intro g dg
  have hg0 : g 0 = (∑ i, z i * K i) - 1 := by
    have hterm : ∀ i, z i * (K i - 1) / (1 + 0 * (K i - 1)) = z i * K i - z i := by
      intro i; ring
    simp only [g, hterm, Finset.sum_sub_distrib, hz]
  have hg1 : g 1 = 1 - ∑ i, z i / K i := by
    have hterm : ∀ i, z i * (K i - 1) / (1 + 1 * (K i - 1)) = z i - z i / K i := by
      intro i
      have hKi : K i ≠ 0 := (hK i).ne'
      have hden : 1 + 1 * (K i - 1) = K i := by ring
      rw [hden]
      field_simp [hKi]
    simp only [g, hterm, Finset.sum_sub_distrib, hz]
  have hderiv : ∀ β ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg β) β := by
    intro β hβ
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => hasDerivAt_term (z := z i) (hK i) hβ)
    convert hsum using 1
    simp [dg, Finset.sum_neg_distrib]
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun β hβ => (hderiv β hβ).continuousAt.continuousWithinAt
  have hnondeg : (∃ i, 0 < z i ∧ K i ≠ 1) →
      StrictAntiOn g (Icc (0 : ℝ) 1) ∧
      (∀ β ∈ Icc (0 : ℝ) 1, dg β < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔ 0 < g 0 ∧ g 1 < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔
        1 < ∑ i, z i * K i ∧ 1 < ∑ i, z i / K i) ∧
      (∀ β₁ ∈ Icc (0 : ℝ) 1, ∀ β₂ ∈ Icc (0 : ℝ) 1,
        g β₁ = 0 → g β₂ = 0 → β₁ = β₂) := by
    rintro ⟨i₀, hzi₀, hKi₀⟩
    have hanti : StrictAntiOn g (Icc (0 : ℝ) 1) := by
      intro β₁ hβ₁ β₂ hβ₂ hlt
      have hdiff : g β₁ - g β₂ =
          ∑ i, (β₂ - β₁) * z i * (K i - 1) ^ 2 /
            ((1 + β₁ * (K i - 1)) * (1 + β₂ * (K i - 1))) := by
        simp only [g, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd1 : 1 + β₁ * (K i - 1) ≠ 0 := (denom_pos_on_Icc (hK i) hβ₁).ne'
        have hd2 : 1 + β₂ * (K i - 1) ≠ 0 := (denom_pos_on_Icc (hK i) hβ₂).ne'
        rw [div_sub_div _ _ hd1 hd2]
        congr 1
        ring
      have hpos_sum : 0 < ∑ i, (β₂ - β₁) * z i * (K i - 1) ^ 2 /
          ((1 + β₁ * (K i - 1)) * (1 + β₂ * (K i - 1))) := by
        refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · have h1 : 0 < β₂ - β₁ := sub_pos.mpr hlt
          have h2 : 0 ≤ z i := hz₀ i
          have h3 : 0 < 1 + β₁ * (K i - 1) := denom_pos_on_Icc (hK i) hβ₁
          have h4 : 0 < 1 + β₂ * (K i - 1) := denom_pos_on_Icc (hK i) hβ₂
          positivity
        · have h1 : 0 < β₂ - β₁ := sub_pos.mpr hlt
          have h2 : K i₀ - 1 ≠ 0 := sub_ne_zero.mpr hKi₀
          have h3 : 0 < 1 + β₁ * (K i₀ - 1) := denom_pos_on_Icc (hK i₀) hβ₁
          have h4 : 0 < 1 + β₂ * (K i₀ - 1) := denom_pos_on_Icc (hK i₀) hβ₂
          positivity
      linarith
    have hdg_neg : ∀ β ∈ Icc (0 : ℝ) 1, dg β < 0 := by
      intro β hβ
      have hpos_sum : 0 < ∑ i, z i * (K i - 1) ^ 2 / (1 + β * (K i - 1)) ^ 2 := by
        refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · have h1 : 0 ≤ z i := hz₀ i
          have h2 : 0 < 1 + β * (K i - 1) := denom_pos_on_Icc (hK i) hβ
          positivity
        · have h1 : K i₀ - 1 ≠ 0 := sub_ne_zero.mpr hKi₀
          have h2 : 0 < 1 + β * (K i₀ - 1) := denom_pos_on_Icc (hK i₀) hβ
          positivity
      simp only [dg]
      linarith
    have hroot_g : (∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔ 0 < g 0 ∧ g 1 < 0 := by
      constructor
      · rintro ⟨β, hβ, hgβ⟩
        have hβIcc : β ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2.le⟩
        have h0 : g β < g 0 := hanti (left_mem_Icc.mpr zero_le_one) hβIcc hβ.1
        have h1 : g 1 < g β := hanti hβIcc (right_mem_Icc.mpr zero_le_one) hβ.2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩
        have hmem : (0 : ℝ) ∈ Icc (g 1) (g 0) := ⟨h1.le, h0.le⟩
        obtain ⟨β, hβ, hgβ⟩ := intermediate_value_Icc' zero_le_one hcont hmem
        have hne0 : β ≠ 0 := fun e => by rw [e] at hgβ; linarith
        have hne1 : β ≠ 1 := fun e => by rw [e] at hgβ; linarith
        exact ⟨β, ⟨lt_of_le_of_ne hβ.1 hne0.symm, lt_of_le_of_ne hβ.2 hne1⟩, hgβ⟩
    have hroot_sum : (∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔
        1 < ∑ i, z i * K i ∧ 1 < ∑ i, z i / K i := by
      rw [hroot_g, hg0, hg1]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have huniq : ∀ β₁ ∈ Icc (0 : ℝ) 1, ∀ β₂ ∈ Icc (0 : ℝ) 1,
        g β₁ = 0 → g β₂ = 0 → β₁ = β₂ := fun β₁ h1 β₂ h2 e1 e2 =>
      hanti.injOn h1 h2 (e1.trans e2.symm)
    exact ⟨hanti, hdg_neg, hroot_g, hroot_sum, huniq⟩
  have hdeg : (∀ i, 0 < z i → K i = 1) → ∀ β : ℝ, g β = 0 := by
    intro hall β
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_lt_of_le (hz₀ i) with h0 | hpos
    · simp [← h0]
    · simp [hall i hpos]
  exact ⟨hg0, hg1, hderiv, hnondeg,
    by rw [hg0]; constructor <;> intro h <;> linarith,
    by rw [hg1]; constructor <;> intro h <;> linarith,
    hdeg⟩

end WantedExt.Chemistry
