/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NashProductContinuous
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.GameTheory.NashBargainingSolution.continuous_nashProduct`
-/

namespace MathlibExtTest.GameTheory.NashProductContinuous

open MathlibExt.GameTheory.NashBargainingSolution

/-- Positive test of `continuous_nashProduct` on the compact convex square `[0, 2] × [0, 2]` with
disagreement point `(0, 0)`: the Nash product is continuous and attains a positive maximum on the
feasible set. -/
theorem nashProduct_continuous_on_square :
    let S : Set (ℝ × ℝ) := Set.Icc 0 2 ×ˢ Set.Icc 0 2
    let d : ℝ × ℝ := (0, 0)
    Continuous (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2)) ∧
      ∃ sMax ∈ S, IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2)) S sMax ∧
        0 < (sMax.1 - d.1) * (sMax.2 - d.2) := by
  intro S d
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ S := (convex_Icc (0 : ℝ) 2).prod (convex_Icc (0 : ℝ) 2)
  have hd : d ∈ S := by simp [S, d]
  have hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2 := ⟨(1, 1), by simp [S], by norm_num⟩
  have hcont := continuous_nashProduct hS hconv hd hstrict
  obtain ⟨sMax, hsMax, hmax⟩ := hS.exists_isMaxOn ⟨d, hd⟩ hcont.continuousOn
  refine ⟨hcont, sMax, hsMax, hmax, ?_⟩
  have hle : ((1 : ℝ) - d.1) * (1 - d.2) ≤ (sMax.1 - d.1) * (sMax.2 - d.2) :=
    hmax (show ((1 : ℝ), (1 : ℝ)) ∈ S by simp [S])
  have hpos : (0 : ℝ) < (1 - d.1) * (1 - d.2) := by simp [d]
  exact hpos.trans_le hle

/-- Negative boundary test when compactness (`hS : IsCompact S`) is dropped: the non-negative
quadrant `[0, ∞) × [0, ∞)` is convex and contains `d = (0, 0)` and `(1, 1)`, yet the Nash product
has no maximum on it. -/
theorem nashProduct_unbounded_without_compactness :
    let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0
    let d : ℝ × ℝ := (0, 0)
    Convex ℝ S ∧ d ∈ S ∧ (∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) ∧
      ¬∃ sMax ∈ S, IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2)) S sMax := by
  intro S d
  refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), by simp [S, d],
    ⟨(1, 1), by simp [S], by norm_num⟩, ?_⟩
  rintro ⟨sMax, hsMax, hmax⟩
  let t : ℝ := max sMax.1 sMax.2 + 1
  have ht0 : 0 ≤ t := by
    have h1 : 0 ≤ sMax.1 := hsMax.1
    linarith [le_max_left sMax.1 sMax.2]
  have hmem : (t, t) ∈ S := ⟨ht0, ht0⟩
  have hle : t * t ≤ sMax.1 * sMax.2 := by
    have := hmax hmem
    simpa [d] using this
  have h1 : sMax.1 < t := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have h2 : sMax.2 < t := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have h01 : 0 ≤ sMax.1 := hsMax.1
  have h02 : 0 ≤ sMax.2 := hsMax.2
  nlinarith

end MathlibExtTest.GameTheory.NashProductContinuous
