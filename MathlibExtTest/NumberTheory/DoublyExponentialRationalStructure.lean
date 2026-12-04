/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.DoublyExponentialRationalStructure

/-!
# Tests for `MathlibExt.NumberTheory.DoublyExponentialRationalStructure`

Positive tests apply `pseudoGreedyExpansion_rational_structure` to `r = 1` and `r = 2 / 3`
(where `e 0 = -1 = -(c 0) / 2` sits on the lower rounding boundary), and negative tests show
that the positivity hypotheses `0 < p` and `0 < q` are both necessary.
-/

namespace MathlibExtTest.NumberTheory.DoublyExponentialRationalStructure

open Filter MetaMathlibExt

-- Positive test: for `p = 1, q = 1`, the witness satisfies `c 0 = 1`, `e 0 = 0`, `c 1 = 1`,
-- and the exponential Big-O bound holds.
example :
    ∃ (c : ℕ → ℕ) (e : ℕ → ℤ),
      c 0 = 1 ∧ e 0 = 0 ∧ c 1 = 1 ∧
      (fun n => (c n : ℝ)) =O[atTop] (fun n => (1.5 : ℝ) ^ n) := by
  obtain ⟨c, e, h1, h2, -, hO2⟩ :=
    pseudoGreedyExpansion_rational_structure (p := 1) (q := 1) Nat.one_pos Nat.one_pos
  obtain ⟨-, hrem0, hgap0⟩ := h1 0
  obtain ⟨-, -, -, -, hsucc0, -⟩ := h2 0
  simp only [Nat.cast_one, div_one, Finset.range_zero, Finset.prod_empty, mul_one,
    Int.cast_one, pseudoGreedyRemainder] at hrem0
  have hc0 : c 0 = 1 := by
    have h : (c 0 : ℝ) = 1 := hrem0.symm
    exact_mod_cast h
  simp only [Nat.cast_one, div_one] at hgap0
  rw [pseudoGreedyGap_one_zero, hc0, Nat.cast_one, div_one] at hgap0
  have he0 : e 0 = 0 := by
    have h : (e 0 : ℝ) = 0 := hgap0.symm
    exact_mod_cast h
  rw [zero_add] at hsucc0
  have hc1 : c 1 = 1 := by omega
  exact ⟨c, e, hc0, he0, hc1, hO2⟩

-- Positive test: for `p = 2, q = 3`, `a 0 = 3`, `e 0 = -1 = -(c 0) / 2`, and `c 1 = 3`.
example :
    let r : ℝ := (2 : ℕ) / (3 : ℕ)
    ∃ (c : ℕ → ℕ) (e : ℕ → ℤ),
      c 0 = 2 ∧ e 0 = -1 ∧ c 1 = 3 ∧
      (fun n => (c n : ℝ)) =O[atTop] (fun n => (∏ k ∈ Finset.range n,
        (pseudoGreedyExpansion r k : ℝ)) / pseudoGreedyExpansion r n) := by
  dsimp only
  obtain ⟨c, e, h1, h2, hO1, -⟩ :=
    pseudoGreedyExpansion_rational_structure (p := 2) (q := 3) (by decide) (by decide)
  obtain ⟨-, hrem0, -⟩ := h1 0
  obtain ⟨-, -, -, ha0, hsucc0, -⟩ := h2 0
  rw [pseudoGreedyRemainder] at hrem0
  simp only [Finset.range_zero, Finset.prod_empty, mul_one] at hrem0
  norm_num at hrem0
  have hc0 : c 0 = 2 := by
    have h : (c 0 : ℝ) = 2 := by linarith
    exact_mod_cast h
  have hexp0 : pseudoGreedyExpansion (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) 0 = 3 := by
    rw [pseudoGreedyExpansion, pseudoGreedyRemainder, Int.floor_eq_iff]
    norm_num
  have he0 : e 0 = -1 := by
    simp only [Finset.range_zero, Finset.prod_empty, mul_one] at ha0
    rw [hexp0, hc0] at ha0
    push_cast at ha0
    norm_num at ha0
    have h : (e 0 : ℝ) = -1 := by linarith
    exact_mod_cast h
  rw [zero_add] at hsucc0
  have hc1 : c 1 = 3 := by omega
  exact ⟨c, e, hc0, he0, hc1, hO1⟩

-- Negative test: `0 < p` is necessary (`p = 0, q = 1` violates the remainder formula).
example :
    ¬ (let r : ℝ := (0 : ℕ) / (1 : ℕ)
      let a : ℕ → ℤ := pseudoGreedyExpansion r
      let d : ℕ → ℤ := fun n => (1 : ℕ) * ∏ k ∈ Finset.range n, a k
      ∃ (c : ℕ → ℕ) (_e : ℕ → ℤ),
        ∀ n, 0 < c n ∧ pseudoGreedyRemainder r n = (c n : ℝ) / d n) := by
  dsimp only
  rintro ⟨c, _e, hc⟩
  obtain ⟨hc0, hrem0⟩ := hc 0
  simp only [pseudoGreedyRemainder, Nat.cast_zero, Finset.range_zero,
    Finset.prod_empty, mul_one, Nat.cast_one, Int.cast_one, div_one] at hrem0
  have hpos : (0 : ℝ) < c 0 := Nat.cast_pos.mpr hc0
  linarith

-- Negative test: `0 < q` is necessary (`p = 1, q = 0` violates the remainder formula).
example :
    ¬ (let r : ℝ := (1 : ℕ) / (0 : ℕ)
      let a : ℕ → ℤ := pseudoGreedyExpansion r
      let d : ℕ → ℤ := fun n => (0 : ℕ) * ∏ k ∈ Finset.range n, a k
      ∃ (c : ℕ → ℕ) (_e : ℕ → ℤ),
        ∀ n, 0 < c n ∧ pseudoGreedyRemainder r n = (c n : ℝ) / d n) := by
  dsimp only
  rintro ⟨c, _e, hc⟩
  obtain ⟨-, hrem1⟩ := hc 1
  have ha0 : pseudoGreedyExpansion (((1 : ℕ) : ℝ) / ((0 : ℕ) : ℝ)) 0 = 1 := by
    rw [pseudoGreedyExpansion, pseudoGreedyRemainder, Int.floor_eq_iff]
    simp only [Nat.cast_zero, div_zero, inv_zero, zero_add]
    norm_num
  rw [pseudoGreedyRemainder_succ, pseudoGreedyRemainder, ha0] at hrem1
  simp only [Nat.cast_zero, Int.cast_zero, zero_mul, div_zero] at hrem1
  norm_num at hrem1

end MathlibExtTest.NumberTheory.DoublyExponentialRationalStructure
