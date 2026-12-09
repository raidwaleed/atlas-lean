/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ExoticKnifePancakeComplete

namespace MetaMathlibExt.ExoticKnifePancakeCompleteTest

/-- Positive nonzero test for `n = 1`: maximum plane regions for 1 long-legged A is `3`. -/
example :
    IsGreatest {N : ℕ | ∃ (c u₁ u₂ : Fin 1 → ℝ × ℝ) (a b : Fin 1 → ℝ),
      (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
        N = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
          (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
          segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i)))}
      3 := by
  simpa using isGreatest_planeRegionCount_longLeggedA 1

/-- Positive nonzero test for `n = 2`: maximum plane regions for 2 long-legged A's is `14`. -/
example :
    IsGreatest {N : ℕ | ∃ (c u₁ u₂ : Fin 2 → ℝ × ℝ) (a b : Fin 2 → ℝ),
      (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
        N = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
          (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
          segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i)))}
      14 := by
  simpa using isGreatest_planeRegionCount_longLeggedA 2

/-- Positive nonzero test for `n = 3`: maximum plane regions for 3 long-legged A's is `34`. -/
example :
    IsGreatest {N : ℕ | ∃ (c u₁ u₂ : Fin 3 → ℝ × ℝ) (a b : Fin 3 → ℝ),
      (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
        N = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
          (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
          segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i)))}
      34 := by
  simpa using isGreatest_planeRegionCount_longLeggedA 3

/-- Negative boundary test: for `n = 1`, `4` regions are unattainable (tightness of upper bound). -/
example :
    ¬ ∃ (c u₁ u₂ : Fin 1 → ℝ × ℝ) (a b : Fin 1 → ℝ),
      (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
        4 = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
          (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
          segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i))) := by
  intro h
  have hle : (4 : ℕ) ≤ (9 * 1 ^ 2 - 5 * 1 + 2) / 2 :=
    (isGreatest_planeRegionCount_longLeggedA 1).2 h
  omega

/-- Negative boundary test: for `n = 2`, `13` is strictly below the maximum (not `IsGreatest`). -/
example :
    ¬ IsGreatest {N : ℕ | ∃ (c u₁ u₂ : Fin 2 → ℝ × ℝ) (a b : Fin 2 → ℝ),
      (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
        N = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
          (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
          segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i)))}
      13 := by
  intro h13
  have h14 := isGreatest_planeRegionCount_longLeggedA 2
  have heq : (13 : ℕ) = (9 * 2 ^ 2 - 5 * 2 + 2) / 2 := h13.unique h14
  omega

end MetaMathlibExt.ExoticKnifePancakeCompleteTest
