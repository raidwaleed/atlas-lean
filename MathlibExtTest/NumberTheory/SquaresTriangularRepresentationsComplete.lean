/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquaresTriangularRepresentationsComplete
import Mathlib.Tactic.NormNum

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.SquaresTriangularRepresentationsComplete

/-- Positive test for `sumOfTriangularRepCount_eq_sum_compositions` at `k = 2`, `n = 3`. -/
example :
    (sumOfTriangularRepCount 2 3 : ℚ) =
      ∑ c : Composition 3, (2 : ℚ) ^ c.length / (c.length.factorial : ℚ) *
        (c.blocks.map triangularLogCoeff).prod :=
  sumOfTriangularRepCount_eq_sum_compositions 2 3

/-- Positive test for `sumOfTriangularRepCount_succ` at `k = 3`, `n = 2`. -/
example :
    (sumOfTriangularRepCount 3 3 : ℚ) =
      ∑ j ∈ Finset.range 3,
        (3 : ℚ) * (j + 1) * triangularLogCoeff (j + 1) / (2 + 1) *
          sumOfTriangularRepCount 3 (2 - j) :=
  sumOfTriangularRepCount_succ 3 2

/-- Positive test for `sumOfTriangularRepCount_succ` at negative exponent `k = -1`, `n = 0`,
giving `t_{-1}(1) = -1 ≠ 0`. -/
example : (sumOfTriangularRepCount (-1) 1 : ℚ) = -1 := by
  have h := sumOfTriangularRepCount_succ (-1) 0
  have h0 : sumOfTriangularRepCount (-1) 0 = 1 := by
    have h1 := sumOfTriangularRepCount_eq_sum_compositions (-1) 0
    have hcard : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext1
      rcases hb : c.blocks with _ | ⟨a, tl⟩
      · simp [Composition.ones]
      · exfalso
        have ha : 0 < a := c.blocks_pos (by simp [hb])
        have hs := c.blocks_sum
        rw [hb, List.sum_cons] at hs
        omega
    rw [hcard, Finset.sum_singleton] at h1
    simp only [Composition.ones, Composition.length, List.replicate_zero, List.length_nil,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, List.map_nil, List.prod_nil,
      mul_one] at h1
    exact_mod_cast h1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.sub_zero, h0, Int.cast_one,
    mul_one, triangularLogCoeff_small.1] at h
  linarith

/-- Negative test: replacing `Odd (m / d)` by `Odd d` in `triangularLogCoeff` (as misprinted in
the source paper) causes `sumOfTriangularRepCount_eq_sum_compositions` to fail at `k = 1`,
`n = 2`, since `t_1(2) = 0` whereas the misprinted sum evaluates to `1`. -/
example :
    let wrongLogCoeff : ℕ → ℚ := fun m =>
      ∑ d ∈ m.divisors, if Odd d then (1 : ℚ) / d else -((1 : ℚ) / d)
    (sumOfTriangularRepCount 1 2 : ℚ) ≠
      ∑ c : Composition 2, (1 : ℚ) ^ c.length / (c.length.factorial : ℚ) *
        (c.blocks.map wrongLogCoeff).prod := by
  intro wrongLogCoeff
  have hlhs : (sumOfTriangularRepCount 1 2 : ℚ) = 0 := by
    rw [sumOfTriangularRepCount_one, coeff_triangularThetaSeries_small.2.2.1, Int.cast_zero]
  have hw1 : wrongLogCoeff 1 = 1 := by
    dsimp only [wrongLogCoeff]; decide +kernel
  have hw2 : wrongLogCoeff 2 = 1 / 2 := by
    dsimp only [wrongLogCoeff]; decide +kernel
  have hrhs : ∑ c : Composition 2, (1 : ℚ) ^ c.length / (c.length.factorial : ℚ) *
      (c.blocks.map wrongLogCoeff).prod = 1 := by
    let c1 : Composition 2 := ⟨[2], by simp, by simp⟩
    let c2 : Composition 2 := ⟨[1, 1], by simp, by simp⟩
    have huniv : (Finset.univ : Finset (Composition 2)) = {c1, c2} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hb : c.blocks with _ | ⟨a, tl⟩
      · have hs := c.blocks_sum; rw [hb, List.sum_nil] at hs; omega
      · have ha : 0 < a := c.blocks_pos (by simp [hb])
        rcases tl with _ | ⟨b, tl'⟩
        · left; ext1
          have hs := c.blocks_sum; rw [hb, List.sum_singleton] at hs
          simp [c1, hb, hs]
        · have hb' : 0 < b := c.blocks_pos (by simp [hb])
          rcases tl' with _ | ⟨d, tl''⟩
          · right; ext1
            have hs := c.blocks_sum; rw [hb, List.sum_cons, List.sum_singleton] at hs
            have : a = 1 ∧ b = 1 := by omega
            simp [c2, hb, this.1, this.2]
          · exfalso
            have hd : 0 < d := c.blocks_pos (by simp [hb])
            have hs := c.blocks_sum
            rw [hb, List.sum_cons, List.sum_cons, List.sum_cons] at hs
            omega
    have hne : c1 ≠ c2 := by
      intro h
      have := congrArg Composition.blocks h
      simp [c1, c2] at this
    rw [huniv, Finset.sum_pair hne]
    simp only [c1, c2, Composition.length, List.length_cons, List.length_nil, one_pow,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hw1, hw2]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end MathlibExtTest.NumberTheory.SquaresTriangularRepresentationsComplete
