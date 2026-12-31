/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LotkaTransform

/-! The zero extension gives the same Lotka equations as direct integration over `[0,∞)`. -/

open MeasureTheory Filter Topology Set
open Domains.Biology.Ecology.LotkaTransform
open Domains.Biology.Ecology.LotkaCharacteristicRoot (charFun charFun_indicator)
open WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted (charFunComplex)

example (φ : ℝ → ℝ) (hm : Measurable φ) (hφ : ∀ a ≥ 0, 0 ≤ φ a) :
    let μ := volume.restrict (Ici (0 : ℝ))
    ¬ (φ =ᵐ[μ] fun _ => 0) → (∀ s : ℝ, Integrable (fun a => Real.exp (-s * a) * φ a) μ) →
    let F := fun s : ℝ => ∫ a, Real.exp (-s * a) * φ a ∂μ
    let G := fun z : ℂ => ∫ a : ℝ, Complex.exp (-z * a) * (φ a : ℂ) ∂μ
    let R := ∫ a, φ a ∂μ
    Continuous F ∧ StrictAnti F ∧ Tendsto F atBot atTop ∧ Tendsto F atTop (𝓝 0) ∧
    (∃! r, F r = 1) ∧ ∀ r, F r = 1 → (0 < r ↔ 1 < R) ∧ (r = 0 ↔ R = 1) ∧ (r < 0 ↔ R < 1) ∧
      ∀ z : ℂ, G z = 1 → z.im ≠ 0 → z.re < r := by
  intro μ hne hint F G R
  have hF : F = charFun ((Ici 0).indicator φ) := by
    funext s
    simp only [F, μ, charFun_indicator _ _ measurableSet_Ici, neg_mul]
  rw [hF]
  obtain ⟨hc, ha, hb, ht⟩ := shape hm hφ hne hint
  obtain ⟨hu, hs⟩ := existsUnique_and_replacement hm hφ hne hint
  refine ⟨hc, ha, hb, ht, hu, fun r hr => ?_⟩
  obtain ⟨hp, h₀, hn⟩ := hs r hr
  refine ⟨hp, h₀, hn, fun z hz him => re_lt_of_nonreal_root hm hφ hne hint hr ?_ him⟩
  rw [← hz, charFunComplex]
  dsimp only [G, μ]
  rw [← integral_indicator measurableSet_Ici]
  congr 1
  funext a
  by_cases ha : a ∈ Ici (0 : ℝ) <;> simp [ha, neg_mul]
