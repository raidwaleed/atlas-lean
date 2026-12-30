/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.MailletLargenessGoswamiHuangWuRatio

/-!
# Tests for positive rationals as ratios of Kronecker numbers

The theorem is used at a rational above `1`, at one below `1`, at `1` and at every positive natural
number, and the conclusion is shown to fail at `-1`, so its positivity hypothesis matters.
-/

namespace MathlibExtTest.NumberTheory.MailletLargenessGoswamiHuangWuRatio

open MathlibExt.NumberTheory.MailletLargenessWanted

/-- At `q = 3 / 2`: two positive Kronecker numbers satisfy `2 * k₁ = 3 * k₂`. -/
example : ∃ k₁ k₂ : ℕ, IsKroneckerNumber k₁ ∧ IsKroneckerNumber k₂ ∧ 0 < k₁ ∧ 0 < k₂ ∧
    2 * k₁ = 3 * k₂ := by
  obtain ⟨k₁, k₂, h₁, h₂, hpos, h⟩ := goswami_huang_wu_ratio (3 / 2) (by norm_num)
  have hne : (k₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [div_eq_div_iff two_ne_zero hne] at h
  have h' : 3 * k₂ = k₁ * 2 := by exact_mod_cast h
  exact ⟨k₁, k₂, h₁, h₂, by omega, hpos, by omega⟩

/-- At `q = 2 / 7`, below `1`: two Kronecker numbers satisfy `7 * k₁ = 2 * k₂` and `k₁ < k₂`. -/
example : ∃ k₁ k₂ : ℕ, IsKroneckerNumber k₁ ∧ IsKroneckerNumber k₂ ∧ k₁ < k₂ ∧
    7 * k₁ = 2 * k₂ := by
  obtain ⟨k₁, k₂, h₁, h₂, hpos, h⟩ := goswami_huang_wu_ratio (2 / 7) (by norm_num)
  have hne : (k₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [div_eq_div_iff (by norm_num) hne] at h
  have h' : 2 * k₂ = k₁ * 7 := by exact_mod_cast h
  exact ⟨k₁, k₂, h₁, h₂, by omega, by omega⟩

/-- At `q = 1`, bounded gaps between primes: for some `d > 0` there are infinitely many primes `p`
with `p + d` prime. -/
example : ∃ d : ℕ, 0 < d ∧ {p : ℕ | p.Prime ∧ (p + d).Prime}.Infinite := by
  obtain ⟨-, d, -, hd, hpos, -⟩ := goswami_huang_wu_ratio 1 one_pos
  refine ⟨d, hpos, (hd.2.image (f := Prod.snd) ?_).mono ?_⟩
  · rintro ⟨p, r⟩ ⟨-, -, h⟩ ⟨p', r'⟩ ⟨-, -, h'⟩ hr
    simp only at h h' hr
    exact Prod.ext (by simp only; omega) hr
  · rintro _ ⟨⟨p, r⟩, ⟨hp, hr, h⟩, rfl⟩
    refine ⟨hr, ?_⟩
    rwa [Nat.add_comm, h]

/-- Every `n > 0` has a positive multiple that is a Kronecker number, so there are infinitely many
Kronecker numbers. -/
example : {k : ℕ | IsKroneckerNumber k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨k₁, k₂, h₁, -, hpos, h⟩ := goswami_huang_wu_ratio ((a + 1 : ℕ) : ℚ)
    (Nat.cast_pos.mpr a.succ_pos)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hpos.ne')] at h
  have h' : (a + 1) * k₂ = k₁ := by exact_mod_cast h
  exact ⟨k₁, h₁, h' ▸ (Nat.lt_succ_self a).trans_le (Nat.le_mul_of_pos_right _ hpos)⟩

/-- The hypothesis `0 < q` matters: `-1` is not a ratio of Kronecker numbers. -/
example : ¬ ∃ k₁ k₂ : ℕ, IsKroneckerNumber k₁ ∧ IsKroneckerNumber k₂ ∧ 0 < k₂ ∧
    (-1 : ℚ) = (k₁ : ℚ) / (k₂ : ℚ) := by
  rintro ⟨k₁, k₂, -, -, -, h⟩
  have h₀ : (0 : ℚ) ≤ (k₁ : ℚ) / (k₂ : ℚ) := div_nonneg (Nat.cast_nonneg k₁) (Nat.cast_nonneg k₂)
  exact absurd (h₀.trans_eq h.symm) (by norm_num)

/-- An odd number is not a Kronecker number, so the numbers the theorem gives are even. -/
example : ¬ IsKroneckerNumber 3 := fun h => absurd h.1 (by decide)

end MathlibExtTest.NumberTheory.MailletLargenessGoswamiHuangWuRatio
