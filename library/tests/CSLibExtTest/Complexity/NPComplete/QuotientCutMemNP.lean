/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.QuotientCutMemNP

/-! # QUOTIENT CUT certificate checks -/

namespace MetaMathlibExt.Complexity.NPComplete.QuotientCut

open MetaMathlibExt.BitstringEncoding

private def accepts (i : QuotientCutInstance) (bs : List Bool) : Bool := decide (Check i bs)

private def tags : List Bool := [true, false, false]

-- Only the first two edges cross. Their total cost is exactly three times the smaller weight.
example : accepts (3, [2, 1, 3], [(0, 1, 2), (2, 0, 4), (1, 2, 99)], 3) tags = true := by
  decide

-- A cost of seven fails even though truncating 7 / 2 to an integer would give three.
example : accepts (3, [2, 1, 3], [(0, 1, 7)], 3) tags = false := by decide

-- Zero cost cannot compensate for a zero denominator.
example : accepts (2, [0, 2], [], 1) [true, false] = false := by decide

-- Each bit refers to the vertex at its own position, so here the cut has weight zero.
example : accepts (3, [0, 2, 3], [], 1) tags = false := by decide

-- A certificate may stop early: vertices without a bit are outside the cut.
example : accepts (3, [2, 1, 3], [(0, 1, 2), (2, 0, 4), (1, 2, 99)], 3) [true] = true := by
  decide

-- The same unordered pair cannot occur twice, even with reversed ends or different costs.
example : accepts (3, [2, 1, 3], [(0, 1, 1), (1, 0, 2)], 3) tags = false := by decide
example : accepts (3, [2, 1, 3], [(0, 1, 1), (0, 1, 1)], 3) tags = false := by decide

-- The noncanonical one-bit payload `false` also decodes to the vertex count two.
private def noncanonical : List Bool :=
  delimit [false] ++ bitEncode (([1, 1], [], 1) : List ℕ × List (ℕ × ℕ × ℕ) × ℕ)

private theorem noncanonical_yes : quotientCutDec noncanonical = true := by
  have h : bitDecode (α := QuotientCutInstance) noncanonical = some (2, [1, 1], [], 1) := rfl
  simp only [quotientCutDec, h, decide_eq_true_eq]
  exact ⟨by simp [WellFormed, BBalancedCut.WellFormed, toBBalancedCut], {0}, by simp, by decide,
    by decide⟩

-- A verifier for the public theorem accepts that string with some certificate and rejects a
-- malformed instance frame with every certificate within the length bound.
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool, Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanonical.length ∧ R (noncanonical, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hp, hR⟩ := quotientCut_mem_NP
  exact ⟨p, R, hp, (hR _).mp noncanonical_yes, fun w hw => Bool.eq_false_iff.mpr fun h =>
    absurd ((hR [true]).mpr ⟨w, hw, h⟩) (by decide)⟩

end MetaMathlibExt.Complexity.NPComplete.QuotientCut
