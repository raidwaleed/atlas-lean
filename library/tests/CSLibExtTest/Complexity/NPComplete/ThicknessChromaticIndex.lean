/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThicknessChromaticIndex
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar

/-! # Tests for CHROMATIC INDEX on graphs of bounded thickness -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open ThicknessChromaticIndex
open EdgeColoring (EdgeColoringInstance)

example : Cslib.Complexity.NPComplete (thicknessChromaticIndexDec 2) :=
  thicknessChromaticIndex_npComplete 2 le_rfl

-- Three colors are enough for the edges of a triangle. Extra layers may be empty.
example (k : ℕ) (hk : 1 ≤ k) : thicknessChromaticIndexDec k
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : EdgeColoringInstance)) = true := by
  simp only [thicknessChromaticIndexDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by unfold EdgeColoring.WellFormed; decide,
    GraphThickness.GraphThicknessFeasible.of_isPlanar hk CompleteGraphFour.triangle_isPlanar,
    by decide⟩, [0, 1, 2], rfl, by decide, by decide⟩

-- Two colors are not, whatever the number of layers.
example (k : ℕ) : thicknessChromaticIndexDec k
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2) : EdgeColoringInstance)) = false := by
  simp only [thicknessChromaticIndexDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, c, hl, hc, hne⟩
  match c, hl with
  | [x, y, z], _ =>
    have h₁ : x ≠ y := hne 0 (by decide) 1 (by decide) (by decide) (by decide)
    have h₂ : y ≠ z := hne 1 (by decide) 2 (by decide) (by decide) (by decide)
    have h₃ : x ≠ z := hne 0 (by decide) 2 (by decide) (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
    omega

-- With no layers there is nowhere to put even one edge.
example : ¬ WellFormed 0 (2, [(0, 1)], 1) := by
  rintro ⟨_, ⟨f, _⟩, _⟩
  exact Fin.elim0 (f ⟨0, by decide⟩)

-- The number of colors must be positive, even when there are no edges to color.
example (k : ℕ) : thicknessChromaticIndexDec k
    (bitEncode ((2, [], 0) : EdgeColoringInstance)) = false := by
  simp [thicknessChromaticIndexDec, WellFormed]

-- An edge may be listed in one direction only.
example (k : ℕ) : thicknessChromaticIndexDec k
    (bitEncode ((2, [(0, 1), (1, 0)], 2) : EdgeColoringInstance)) = false := by
  simp [thicknessChromaticIndexDec, WellFormed, EdgeColoring.WellFormed]

example (k : ℕ) : thicknessChromaticIndexDec k [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [thicknessChromaticIndexDec, h]
