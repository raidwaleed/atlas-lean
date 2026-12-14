/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import MathlibExt.Geometry.Euclidean.IncircleTouchChordMedian

/-!
# Tests for `MathlibExt.Geometry.Euclidean.IncircleTouchChordMedian`

Covers `Affine.Triangle.touchChord_inradius_median_concur` on the concrete 3-4-5 right triangle
in $\mathbb{R}^2$ (positive nonzero test), plus a genuine negative boundary test showing that
replacing the median $AM$ with the side line $AB$ breaks concurrence at the midpoint $M$.
-/

namespace MathlibExtTest.Geometry.Euclidean.IncircleTouchChordMedian

open Affine AffineSubspace
open scoped Affine

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def pt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

private noncomputable def triangle345 : Triangle ℝ Plane where
  points := ![pt 0 0, pt 3 0, pt 0 4]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg i
    have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hfin] at hg
    have h0 := congr_arg (fun v : Plane => v 0) hg
    have h1 := congr_arg (fun v : Plane => v 1) hg
    simp [pt] at h0 h1
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h0
    · exact h1

/-- Positive nonzero test: on the 3-4-5 right triangle in $\mathbb{R}^2$,
`touchChord_inradius_median_concur` produces a point `N` on all three lines `EF`, `DI`, `AM`. -/
example :
    ∃ N : Plane,
      N ∈ line[ℝ, triangle345.touchpoint ∅ 1, triangle345.touchpoint ∅ 2] ∧
      N ∈ line[ℝ, triangle345.touchpoint ∅ 0, triangle345.incenter] ∧
      N ∈ line[ℝ, triangle345.points 0,
        midpoint ℝ (triangle345.points 1) (triangle345.points 2)] :=
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  triangle345.touchChord_inradius_median_concur

/-- Genuine negative boundary test: on the 3-4-5 right triangle, replacing the median `AM` by the
side line `line[ℝ, A, B]` drops the midpoint `M = (3/2, 2)` from the line (every point on `AB` has
second coordinate `0`, whereas `M` has second coordinate `2 ≠ 0`). -/
example :
    midpoint ℝ (triangle345.points 1) (triangle345.points 2) ∉
      line[ℝ, triangle345.points 0, triangle345.points 1] := by
  intro hmem
  let S : AffineSubspace ℝ Plane :=
    { carrier := {p | p 1 = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h₁ h₂ h₃ => by
        change (c • (p₁ - p₂) + p₃) 1 = 0
        simp at h₁ h₂ h₃
        simp [h₁, h₂, h₃] }
  have hA : triangle345.points 0 ∈ S := by change (pt 0 0) 1 = 0; simp [pt]
  have hB : triangle345.points 1 ∈ S := by change (pt 3 0) 1 = 0; simp [pt]
  have hM : midpoint ℝ (triangle345.points 1) (triangle345.points 2) ∈ S :=
    affineSpan_pair_le_of_mem_of_mem hA hB hmem
  change (midpoint ℝ (triangle345.points 1) (triangle345.points 2)) 1 = 0 at hM
  simp [triangle345, pt, midpoint_eq_smul_add] at hM

end MathlibExtTest.Geometry.Euclidean.IncircleTouchChordMedian
