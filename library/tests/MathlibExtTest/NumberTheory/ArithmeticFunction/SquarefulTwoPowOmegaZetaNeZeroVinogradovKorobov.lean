/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmegaZetaNeZeroVinogradovKorobov
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the Vinogradov–Korobov zero-free region

The first example applies `MetaMathlibExt.zeta_ne_zero_vinogradov_korobov` at heights `t` and
`-t`, at every real part from the left edge of the region on; this edge lies strictly to the left
of `Re s = 1`. The second example derives a classical zero-free region with the constant `1`:
for large `|t|`, `ζ(σ + it) ≠ 0` whenever `σ ≥ 1 - 1 / log |t|`.
-/

open Complex

namespace MathlibExtTest.NumberTheory.ArithmeticFunction
namespace SquarefulTwoPowOmegaZetaNeZeroVinogradovKorobov

@[expose] public section

/-- The width `C / ((log t)^(2/3) (log log t)^(1/3))` of the region at height `t`. -/
private noncomputable def width (C t : ℝ) : ℝ :=
  C / (Real.log t ^ ((2 : ℝ) / 3) * Real.log (Real.log t) ^ ((1 : ℝ) / 3))

private lemma width_pos {C t : ℝ} (hC : 0 < C) (ht : 3 ≤ t) : 0 < width C t := by
  have h1 : 1 < Real.log t := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h2 : 0 < Real.log (Real.log t) := Real.log_pos h1
  unfold width
  positivity

/-- For `t ≥ t₀` the region reaches strictly left of the line `Re s = 1`, and every point
`σ ± it` with `σ ≥ 1 - width C t`, in the upper and in the lower half-plane, is not a zero of
`ζ`. -/
example : ∃ C t₀ : ℝ, 0 < C ∧ 3 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → 1 - width C t < 1 ∧
    ∀ σ : ℝ, 1 - width C t ≤ σ →
      riemannZeta (σ + t * I) ≠ 0 ∧ riemannZeta (σ - t * I) ≠ 0 := by
  obtain ⟨C, t₀, hC, ht₀, h⟩ := MetaMathlibExt.zeta_ne_zero_vinogradov_korobov
  refine ⟨C, t₀, hC, ht₀, fun t ht => ⟨by linarith [width_pos hC (ht₀.trans ht)], ?_⟩⟩
  intro σ hσ
  have ht0 : 0 ≤ t := by linarith
  constructor
  · have habs : |((σ : ℂ) + t * I).im| = t := by simp [abs_of_nonneg ht0]
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    exact h _ (by rw [habs]; exact ht) (by rw [habs, hre]; exact hσ)
  · have habs : |((σ : ℂ) - t * I).im| = t := by simp [abs_of_nonneg ht0]
    have hre : ((σ : ℂ) - t * I).re = σ := by simp
    exact h _ (by rw [habs]; exact ht) (by rw [habs, hre]; exact hσ)

/-- For `C > 0` and all large `x`, `x ^ (2/3) * (log x) ^ (1/3) ≤ C * x`. -/
private lemma rpow_mul_log_rpow_le {C : ℝ} (hC : 0 < C) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    x ^ ((2 : ℝ) / 3) * Real.log x ^ ((1 : ℝ) / 3) ≤ C * x := by
  refine ⟨max 1 (16 / C ^ 6), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  -- `log x ≤ 2 √x ≤ C ^ 3 x`
  have hsq : 4 / C ^ 3 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) hx0.le, div_pow, ← pow_mul]
    exact le_trans (by norm_num) ((le_max_right _ _).trans hx)
  have hlog : Real.log x ≤ C ^ 3 * x := by
    have h1 := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 : 2 * Real.sqrt x * Real.sqrt x = 2 * x := by
      rw [mul_assoc, Real.mul_self_sqrt hx0.le]
    have h3 : 4 * Real.sqrt x ≤ C ^ 3 * Real.sqrt x * Real.sqrt x := by
      rw [div_le_iff₀ (by positivity)] at hsq
      nlinarith [Real.sqrt_nonneg x]
    nlinarith [Real.sqrt_nonneg x, Real.mul_self_sqrt hx0.le]
  calc x ^ ((2 : ℝ) / 3) * Real.log x ^ ((1 : ℝ) / 3)
      ≤ x ^ ((2 : ℝ) / 3) * (C ^ 3 * x) ^ ((1 : ℝ) / 3) := by gcongr
    _ = C * x := by
      rw [Real.mul_rpow (by positivity) hx0.le, ← Real.rpow_natCast C 3,
        ← Real.rpow_mul hC.le]
      norm_num
      rw [mul_left_comm, ← Real.rpow_add hx0]
      norm_num

/-- A classical zero-free region with the constant `1`. -/
example : ∃ t₀ : ℝ, ∀ s : ℂ, t₀ ≤ |s.im| → 1 - 1 / Real.log |s.im| ≤ s.re →
    riemannZeta s ≠ 0 := by
  obtain ⟨C, t₀, hC, ht₀, h⟩ := MetaMathlibExt.zeta_ne_zero_vinogradov_korobov
  obtain ⟨X, hX1, hX⟩ := rpow_mul_log_rpow_le hC
  refine ⟨max t₀ (Real.exp X), fun s hs hre => h s ((le_max_left _ _).trans hs) ?_⟩
  set t := |s.im|
  have ht3 : 3 ≤ t := ht₀.trans ((le_max_left _ _).trans hs)
  have hXt : X ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (le_max_right _ _).trans hs
  have hL1 : 1 < Real.log t := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLL : 0 < Real.log (Real.log t) := Real.log_pos hL1
  have hD : 0 < Real.log t ^ ((2 : ℝ) / 3) * Real.log (Real.log t) ^ ((1 : ℝ) / 3) := by
    positivity
  have key : 1 / Real.log t ≤
      C / (Real.log t ^ ((2 : ℝ) / 3) * Real.log (Real.log t) ^ ((1 : ℝ) / 3)) := by
    rw [div_le_div_iff₀ (by linarith) hD, one_mul]
    exact hX _ hXt
  linarith

end

end SquarefulTwoPowOmegaZetaNeZeroVinogradovKorobov
end MathlibExtTest.NumberTheory.ArithmeticFunction
