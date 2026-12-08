/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.MinkowskiCaratheodoryComplete

namespace MathlibExt.Geometry.MinkowskiCaratheodoryCompleteTest

open Set
open MathlibExt.Geometry.MinkowskiCaratheodoryWanted.ConvexGeometry

/-- Positive test 1: in `ℝ` (`finrank = 1`), the midpoint `1/2` of `[0, 1]` lies in the convex
hull of at most `2` extreme points of `[0, 1]`. -/
example :
    ∃ t : Finset ℝ,
      (↑t : Set ℝ) ⊆ (Icc (0 : ℝ) 1).extremePoints ℝ ∧
      t.card ≤ Module.finrank ℝ ℝ + 1 ∧
      (1 / 2 : ℝ) ∈ convexHull ℝ (↑t : Set ℝ) :=
  mem_convexHull_finset_extremePoints_of_mem_compact_convex
    isCompact_Icc (convex_Icc 0 1) (by norm_num)

/-- Positive test 2: in `ℝ × ℝ` (`finrank = 2`), the center `(1/2, 1/2)` of the compact convex
unit square `[0, 1] × [0, 1]` lies in the convex hull of at most `3` extreme points. -/
example :
    ∃ t : Finset (ℝ × ℝ),
      (↑t : Set (ℝ × ℝ)) ⊆ ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)).extremePoints ℝ ∧
      t.card ≤ Module.finrank ℝ (ℝ × ℝ) + 1 ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ convexHull ℝ (↑t : Set (ℝ × ℝ)) :=
  mem_convexHull_finset_extremePoints_of_mem_compact_convex
    (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc 0 1).prod (convex_Icc 0 1))
    (by constructor <;> norm_num)

/-- Negative boundary test: dropping `IsCompact s` fails even for a bounded open convex set.
The open interval `(0, 1)` has no extreme points, so `1/2 ∈ (0, 1)` cannot lie in the convex
hull of any subset of its extreme points. -/
example :
    ¬ ∃ t : Finset ℝ,
      (↑t : Set ℝ) ⊆ (Ioo (0 : ℝ) 1).extremePoints ℝ ∧
      t.card ≤ Module.finrank ℝ ℝ + 1 ∧
      (1 / 2 : ℝ) ∈ convexHull ℝ (↑t : Set ℝ) := by
  rintro ⟨t, hts, _, hmem⟩
  have hempty : (Ioo (0 : ℝ) 1).extremePoints ℝ = ∅ := by
    ext a
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨ha0, ha1⟩, haext⟩
    have hy : a / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hz : (a + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hseg : a ∈ openSegment ℝ (a / 2) ((a + 1) / 2) := by
      refine ⟨1 - a, a, by linarith, ha0, by ring, ?_⟩
      simp only [smul_eq_mul]
      ring
    have hEq := haext hy hz hseg
    linarith
  rw [hempty, subset_empty_iff, Finset.coe_eq_empty] at hts
  subst hts
  simp at hmem

end MathlibExt.Geometry.MinkowskiCaratheodoryCompleteTest
